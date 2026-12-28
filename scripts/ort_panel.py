#!/usr/bin/env python3
"""Compare nine ARC captures and certify the complete four-model ORT rollout."""

from __future__ import annotations

import argparse
import json
import struct
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

import duckdb
import pyarrow as pa
import pyarrow.parquet as pq

if __package__:
    from . import arc_panel, certify_panel, ort_evidence, rollout
else:
    import arc_panel
    import certify_panel
    import ort_evidence
    import rollout

MODELS = list(ort_evidence.MODELS)
OFF = [f"{m}_off" for m in MODELS]
DEFAULT = [f"{m}_default" for m in MODELS]
LANES = {
    "off": OFF, "default": DEFAULT,
    "qwen-only": ["qwen_two_off", *DEFAULT[1:]],
    "joint": ["qwen_two_off", DEFAULT[1], OFF[2], OFF[3]],
}
SLOTS = {"default": [], "qwen-only": [0], "joint": [0, 2, 3]}


def materialize(root, data, original):
    """Use identical file bytes for captures. Archive replay deliberately changes physical order."""
    for j, (lane, columns) in enumerate(LANES.items()):
        for i, name in enumerate(columns):
            out = root / MODELS[i] / lane
            out.mkdir(parents=True)
            path = out / "decisions.parquet"
            if original:
                path.write_bytes(original[name])
            else:
                table = ort_evidence.project(data, name)
                phase = (97 + 461*i + 167*j) % len(table)
                rolled = pa.concat_tables([table.slice(phase), table.slice(0, phase)])
                pq.write_table(rolled, path, row_group_size=91 + 7*i + j, compression="zstd")


def counts(rows):
    per_model = {}
    for j, name in enumerate(MODELS):
        events = Counter(r["events"][j] for r in rows)
        per_model[name] = {
            "changed": len(rows) - events["missed"] - events["retained"],
            "gains": events["gain"], "losses": events["loss"], "replacements": events["replacement"],
        }
    return per_model


def differences(ids, prior):
    introduced = sorted(ids - prior)
    return {
        "remaining": len(ids & prior), "removed": len(prior - ids), "introduced": len(introduced),
        "first_introduced": introduced[0] if introduced else None,
    }


def witnesses(plans):
    """IDs that stay flagged in every plan leaving a given model on its default path."""
    result = {}
    for i, name in enumerate(MODELS):
        common = set.intersection(*(set(row["affected_ids"]) for row in plans if i not in row["slots"]))
        if common:
            result[name] = {"count": len(common), "first_id": min(common)}
    return result


def run(out, *, source=ort_evidence.EVIDENCE, captures=None, proofs=False, workers=3, jobs=4, batch=61):
    if captures is not None:
        source = out / "evidence"
        data, record, original = ort_evidence.capture(captures, source)
    else:
        data, record = ort_evidence.load(source)
        original = {}
    inputs, panel, policies = (out / name for name in ("inputs", "panel", "rollout"))
    materialize(inputs, data, original)
    panel.mkdir(mode=0o700)
    matrix = arc_panel.run(inputs, MODELS, "off", list(SLOTS), panel, jobs=jobs,
                           workers=workers, chunk=batch, consensus=list(SLOTS))
    sources = record["sources"]
    for lane, names in LANES.items():
        for model, column in zip(MODELS, names, strict=True):
            measured = matrix["files"][f"{model}/{lane}"]
            source_info = sources[column]
            if (measured["predicted_sha256"] != source_info["summary"]["predicted_sha256"]
                    or (original and measured["sha256"] != source_info["decisions_sha256"])):
                raise ValueError(f"{model}/{lane}: matched choices differ from the capture")

    path = panel / "questions.parquet"
    policies.mkdir(mode=0o700)
    replacement = ("qwen", "qwen-only") if data["qwen_off"].equals(data["qwen_two_off"]) else None
    report = rollout.run(path, "default", policies, proofs=proofs, substitute=replacement)
    plans = pq.read_table(policies / "policies.parquet").to_pylist()
    default = set(plans[0]["affected_ids"])
    by_lane = {}
    for lane, slots in SLOTS.items():
        rows = pq.read_table(path, filters=[("variant", "=", lane)]).to_pylist()
        if lane == "default":
            primary = rows
        # Substituting the measured two-pass configuration for the
        # reference requires every matched choice to be equal.
        equivalent = all(a["sample_id"] == b["sample_id"] and a["baseline"] == b["baseline"]
                         and rollout.deployed(a, slots) == b["candidate"]
                         for a, b in zip(primary, rows, strict=True))
        compared = matrix["variants"][lane]
        ids = set(certify_panel.wrong_ids(rows))
        if equivalent:
            policy = plans[sum(1 << j for j in slots)]
            if policy["affected_ids"] != sorted(ids) or policy["changed_questions"] != len(rows) - compared["stable"]:
                raise ValueError(f"wrong projected policy for {lane}")
        by_lane[lane] = {
            "equivalent_policy_slots": slots if equivalent else None,
            "changed_choices": sum(r["changed"] for r in rows),
            "changed_questions": len(rows) - compared["stable"],
            "new_wrong_consensus": compared["new_wrong_consensus"],
            "compared_with_default_errors": differences(ids, default),
            "models": counts(rows),
        }
        if proofs and not equivalent:
            by_lane[lane]["certificate"] = certify_panel.certify(
                path, lane, out / f"proof-{lane}", consensus=True, patterns=panel / "patterns.parquet")
    a, b = sources["qwen_off"], sources["qwen_two_off"]
    result = {
        "source": "captures" if captures is not None else "packed",
        "onnxruntime": a["summary"]["system"]["onnxruntime"],
        "models": MODELS, "questions": matrix["questions"], "source_columns": len(sources),
        "choices_sha256": record["choices_sha256"],
        "qwen_two_off_matches_reference": {
            "recorded_predictions": data["qwen_off"].equals(data["qwen_two_off"]),
            "parquet_digest": a["decisions_sha256"] == b["decisions_sha256"],
            "score_digest": a["summary"]["scores_sha256"] == b["summary"]["scores_sha256"],
            "final_logits_digest": a["summary"]["final_logits_sha256"] == b["summary"]["final_logits_sha256"],
        },
        "variants": by_lane,
        "always_flagged_if_left_on_default": witnesses(plans),
        "rollout": report,
    }
    (out / "report.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group()
    inputs.add_argument("--evidence", type=Path, default=ort_evidence.EVIDENCE,
                        help="packed evidence directory, default examples/ort")
    inputs.add_argument("--capture", type=Path, nargs=3, metavar=("REFERENCE", "DEFAULT", "QWEN_TWO_OFF"),
                        help="two evaluator roots containing MODEL/stock, then one Qwen capture folder")
    parser.add_argument("--workers", type=int, default=3)
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--batch-size", type=int, default=61)
    parser.add_argument("--reject-new-wrong-consensus", nargs="+", choices=list(SLOTS), default=[])
    parser.add_argument("--require-stable", nargs="+", choices=list(SLOTS), default=[])
    parser.add_argument("--certify", action="store_true", help="replay all rollout policies with Lean and Nanoda")
    parser.add_argument("--output", type=Path, help="new private directory for tables and proofs")
    args = parser.parse_args()

    def evaluate(out):
        return run(out, source=args.evidence, captures=args.capture, proofs=args.certify,
                   workers=args.workers, jobs=args.jobs, batch=args.batch_size)

    try:
        if args.output:
            args.output.mkdir(mode=0o700)
            result = evaluate(args.output)
        else:
            with TemporaryDirectory() as tmp:
                result = evaluate(Path(tmp))
    except (OSError, ValueError, RuntimeError, TypeError, LookupError, OverflowError,
            struct.error, pa.ArrowException, duckdb.Error) as exc:
        parser.exit(2, f"ORT panel: {exc}\n")
    print(json.dumps(result, indent=2))
    variants = result["variants"]
    errors = any(variants[key]["new_wrong_consensus"]["questions"] for key in args.reject_new_wrong_consensus)
    changed = any(variants[key]["changed_choices"] for key in args.require_stable)
    return int(errors or changed)


if __name__ == "__main__":
    raise SystemExit(main())

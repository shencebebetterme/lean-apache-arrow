#!/usr/bin/env python3
"""Replay measured SST-2 batch schedules and outputs. No inference or download."""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import struct
from pathlib import Path
from tempfile import TemporaryDirectory

import duckdb
import pyarrow as pa

if __package__:
    from .batches import check_files
else:
    from batches import check_files

ROOT = Path(__file__).resolve().parents[1]
EXCERPT = ROOT / "examples/distilbert-batches.csv"
AFFECTED = [*range(8), *range(520, 528)]


def capture(path):
    with path.open(newline="", encoding="utf-8") as stream:
        rows = list(csv.DictReader(stream))
    index = {int(r["idx"]): r for r in rows}
    if len(index) != len(rows):
        raise ValueError(f"duplicate sample ID in {path}")
    return index


def pair(raw):
    words = raw.split("/")
    if len(words) != 2 or any(len(word) != 8 for word in words):
        raise ValueError("expected two 32-bit words")
    data = bytes.fromhex("".join(words))
    scores = struct.unpack(">ff", data)
    if not all(map(math.isfinite, scores)):
        raise ValueError("non-finite logit")
    # Store both bit patterns exactly. Argmax ties select the first class.
    return int.from_bytes(data, "big"), int(scores[1] > scores[0]), scores


def measurements(logits, controls):
    excerpt = capture(EXCERPT)
    if sorted(excerpt) != AFFECTED:
        raise ValueError("the two complete affected batches are required")
    sources = {"excerpt": EXCERPT}
    records = excerpt
    if logits is not None:
        if controls is None:
            controls = logits.parent.parent / "logits.csv"
        primary, other = capture(logits), capture(controls)
        if sorted(primary) != list(range(872)) or primary.keys() != other.keys():
            raise ValueError("expected all 872 validation IDs in both captures")
        records = {}
        for key, row in primary.items():
            companion = other[key]
            if row["reference"] != companion["ordered/recode"] or row["fp32"] != companion["ordered/fp32"]:
                raise ValueError("reference and control schedules do not share their baseline")
            values = {**row, **companion}
            if key in excerpt and any(values[col] != val for col, val in excerpt[key].items()):
                raise ValueError("an affected score disagrees with the checked-in excerpt")
            records[key] = values
        sources = {"logits": logits, "controls": controls}
    elif controls is not None:
        raise ValueError("--controls requires --logits")
    ids = sorted(records)
    data = {"sample_id": pa.array(ids, pa.int64())}
    for name, logits_col, fp_col in (
        ("ordered", "reference", "fp32"), ("swap", "swapped", "fp32-swapped"),
        ("rerun", "reversed/recode", "reversed/fp32"),
    ):
        values = [pair(records[i][logits_col]) for i in ids]
        data[name + "_bits"] = pa.array([item[0] for item in values], pa.uint64())
        data[name + "_prediction"] = pa.array([item[1] for item in values], pa.int8())
        data[name + "_fp32"] = pa.array([pair(records[i][fp_col])[0] for i in ids], pa.uint64())
    hashes = {key: hashlib.sha256(path.read_bytes()).hexdigest() for key, path in sources.items()}
    return pa.table(data), hashes


def files(db, data, out):
    db.register("capture", data)

    def save(name, sql):
        path = out / f"{name}.parquet"
        db.execute(f"COPY ({sql}) TO ? (FORMAT PARQUET)", [str(path)])
        db.read_parquet(str(path)).create_view(name)
        return path

    reference = save("reference", """
        SELECT sample_id, (sample_id // 8)::INTEGER AS batch_id, (sample_id % 8)::TINYINT AS slot,
               ordered_prediction AS prediction, ordered_bits AS logit_bits, ordered_fp32 AS fp32_bits
        FROM capture ORDER BY sample_id
    """)
    raw = save("swapped", """
        WITH schedule AS (
            SELECT *, CASE sample_id WHEN 0 THEN 520 WHEN 520 THEN 0 ELSE sample_id END AS pos
            FROM capture
        )
        SELECT sample_id, (pos // 8)::INTEGER AS batch_id, (pos % 8)::TINYINT AS slot,
               swap_prediction AS prediction, swap_bits AS logit_bits, swap_fp32 AS fp32_bits
        FROM schedule ORDER BY pos
    """)
    sorted_only = save("resorted", "SELECT * FROM swapped ORDER BY sample_id")
    db.execute("CREATE VIEW worker_requests AS SELECT sample_id FROM swapped")
    db.execute("CREATE VIEW original_plan AS SELECT sample_id, batch_id, slot FROM reference")
    save("rerun_plan", (ROOT / "scripts/distilbert_plan.sql").read_text(encoding="utf-8"))
    repaired = save("repaired", """
        SELECT p.sample_id, p.batch_id, p.slot, c.rerun_prediction AS prediction,
               c.rerun_bits AS logit_bits, c.rerun_fp32 AS fp32_bits
        FROM rerun_plan p JOIN capture c USING (sample_id)
        ORDER BY p.batch_id, p.slot
    """)
    return reference, {"swapped": raw, "resorted": sorted_only, "repaired": repaired}


def oracle(db, expected, candidate):
    # Independent SQL membership oracle using sorted lists of actual IDs.
    rows = db.execute("""
        WITH a AS (
            SELECT *, list(sample_id ORDER BY sample_id) OVER (PARTITION BY batch_id) AS members
            FROM read_parquet(?, file_row_number=true)
        ), b AS (
            SELECT *, list(sample_id ORDER BY sample_id) OVER (PARTITION BY batch_id) AS members
            FROM read_parquet(?, file_row_number=true)
        )
        SELECT a.sample_id, a.file_row_number, b.file_row_number, a.members, b.members,
               a.prediction, b.prediction, a.logit_bits, b.logit_bits, a.fp32_bits, b.fp32_bits,
               a.batch_id, b.batch_id, a.slot, b.slot
        FROM a FULL OUTER JOIN b USING (sample_id)
        ORDER BY a.file_row_number
    """, [str(expected), str(candidate)]).fetchall()
    if any(a is None or b is None for _, a, b, *_ in rows):
        raise ValueError("incomplete sample join")
    return rows


def verify(db, name, ref, candidate, out, certify, scores):
    rows = oracle(db, ref, candidate)
    moved = sum(a != b for _, a, b, *_ in rows)
    changed = [r for r in rows if r[3] != r[4]]
    ids = [r[0] for r in changed]
    repaired = name == "repaired"
    if ids != ([] if repaired else AFFECTED) or moved != {"swapped": 2, "resorted": 0, "repaired": len(rows)}[name]:
        raise ValueError("unexpected membership or row permutation")
    result = {"moved": moved, "membership_changes": len(ids)}
    for column, col, expected in (("prediction", 5, [527]), ("logit_bits", 7, AFFECTED), ("fp32_bits", 9, [])):
        diff = [r for r in rows if r[col] != r[col+1]]
        if [r[0] for r in diff] != ([] if repaired else expected):
            raise ValueError(f"unexpected changes in {column}")
        emit = (name != "resorted" and ((column == "prediction" and certify)
                or (scores and (column == "logit_bits" or not repaired))))
        report = check_files(
            ref, [candidate], id_column="sample_id", batch_column="batch_id", column=column,
            diff_limit=len(rows), trace=True, take_indices=True,
            certificate_dir=out / f"proof-{name}-{column}" if emit else None,
        )
        lean = report["lean"]
        if (lean["take_indices"] != [r[2] for r in rows] or lean["moved_count"] != moved
                or lean["diff"]["rows"] != [r[1] for r in diff] or lean["batches"]["rows"] != [r[1] for r in changed]
                or lean["batches"]["overlap_rows"] != [r[1] for r in diff if r[3] != r[4]]):
            raise ValueError("DuckDB and Lean disagree on the aligned changes")
        for note, r in zip(lean["batches"]["changes"], changed, strict=True):
            if (note["id"] != r[0] or note["candidate_row"] != r[2]
                    or note["expected_size"] != len(r[3]) or note["actual_size"] != len(r[4])
                    or note["missing_id"] != min(set(r[3]) - set(r[4]))
                    or note["added_id"] != min(set(r[4]) - set(r[3]))):
                raise ValueError("a changed peer does not match the SQL join")
        result[column + "_changes"] = len(diff)
        if emit:
            cert = report["certificate"]
            result.setdefault("proofs", {})[column] = {
                "roots": len(cert["roots"]), "declarations": cert["declarations"],
                "snapshot_sha256": cert["snapshot_sha256"], "proof_sha256": cert["proof_sha256"],
            }
        if column == "prediction" and not repaired:
            focus = lean["batches"]["first_overlap"]
            r = diff[0]
            if ((r[11], r[12], r[13], r[14]) != (65, 65, 7, 7)
                    or (focus["id"], focus["missing_id"], focus["added_id"]) != (527, 520, 0)):
                raise ValueError("failed to recover the untouched target in slot 7")
            result["focus"] = {
                **focus, "slot": r[13], "expected_class": r[5], "actual_class": r[6],
                "expected_logits": struct.unpack(">ff", r[7].to_bytes(8, "big")),
                "actual_logits": struct.unpack(">ff", r[8].to_bytes(8, "big")),
            }
    return result


def run(args, out):
    data, hashes = measurements(args.logits, args.controls)
    result = {"rows": len(data), "sha256": hashes, "pyarrow": pa.__version__, "duckdb": duckdb.__version__}
    with duckdb.connect(config={"threads": 2}) as db:
        source, cases = files(db, data, out)
        for name, path in cases.items():
            result[name] = verify(db, name, source, path, out, args.certify or args.certify_scores,
                                  args.certify_scores)
    (out / "report.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logits", type=Path, help="full context/logits.csv from lean-quantization")
    parser.add_argument("--controls", type=Path, help="full schedule logits.csv (default: sibling of context/)")
    parser.add_argument("--certify", action="store_true", help="prove swapped and repaired predictions and memberships")
    parser.add_argument("--certify-scores", action="store_true", help="also prove both score pairs and the FP32 control")
    parser.add_argument("--output", type=Path, help="save exports and optional proofs in a new private directory")
    args = parser.parse_args()
    try:
        if args.output is None:
            with TemporaryDirectory() as tmp:
                result = run(args, Path(tmp))
        else:
            args.output.mkdir(mode=0o700)
            result = run(args, args.output)
    except (ValueError, RuntimeError, OSError, LookupError, duckdb.Error, pa.ArrowException, struct.error) as exc:
        parser.exit(2, f"distilbert batches: {exc}\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

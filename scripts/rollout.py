#!/usr/bin/env python3
"""Audit every model-wide rollback on a labeled, normalized decision matrix."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import duckdb
import pyarrow as pa
import pyarrow.parquet as pq

if __package__:
    from .rollout_proof import certify
else:
    from rollout_proof import certify

SQL = Path(__file__).with_suffix(".sql")
SCHEMA = pa.schema([
    ("mask", pa.int32()), ("slots", pa.list_(pa.int32())), ("restore", pa.list_(pa.string())),
    ("changed_questions", pa.int64()), ("changed_choices", pa.int64()), ("unanimous", pa.int64()),
    ("new_wrong", pa.int64()), ("affected_ids", pa.list_(pa.int64())),
])


def validate(table):
    if not len(table):
        raise ValueError("empty question matrix")
    rows = sorted(table.to_pylist(), key=lambda q: q["sample_id"])
    names = rows[0]["models"]
    if (not isinstance(names, list) or not 1 <= len(names) <= 8 or any(not isinstance(x, str) or not x for x in names)
            or len(set(names)) != len(names)):
        raise ValueError("expected one to eight distinct model names")
    last = -1
    for row in rows:
        key, width = row["sample_id"], row["choices"]
        if type(key) is not int or not last < key < 2**63:
            raise ValueError("expected distinct nonnegative signed 64-bit question IDs")
        if type(width) is not int or not 3 <= width <= 5:
            raise ValueError("expected three to five options")
        if (row["models"] != names or len(row["baseline"]) != len(names) or len(row["candidate"]) != len(names)
                or any(type(v) is not int or not 0 <= v < width
                       for v in [row["gold"], *row["baseline"], *row["candidate"]])):
            raise ValueError("invalid model order or answer")
        last = key
    return rows, names


def deployed(row, slots):
    return [x if i in slots else y for i, (x, y) in enumerate(zip(row["baseline"], row["candidate"], strict=True))]


def evaluate(table, rows, names):
    """DuckDB folds the policy grid. Python recomputes all columns from the individual answers."""
    size = 1 << len(names)
    with duckdb.connect(config={"threads": 2}) as db:
        db.register("questions", table.select(["sample_id", "baseline", "candidate", "gold"]))
        totals = db.execute(SQL.read_text(encoding="utf-8"), [size]).fetchall()
    results = []
    for mask, answer in zip(range(size), totals, strict=True):
        slots = [i for i in range(len(names)) if mask & (1 << i)]
        moved = changed = agreement = 0
        affected = []
        for q in rows:
            active = deployed(q, slots)
            before = q["baseline"]
            moved += before != active
            changed += sum(x != y for x, y in zip(before, active, strict=True))
            if len(set(active)) == 1:
                agreement += 1
                if before != active and active[0] != q["gold"]:
                    affected.append(q["sample_id"])
        if answer != (mask, moved, changed, agreement, affected or None):
            raise ValueError(f"the independent SQL result disagrees with policy {mask}")
        results.append({
            "mask": mask, "slots": slots, "restore": [names[j] for j in slots],
            "changed_questions": moved, "changed_choices": changed, "unanimous": agreement,
            "new_wrong": len(affected), "affected_ids": affected,
        })
    return results


def summarize(result):
    ids = result["affected_ids"]
    return {**{k: v for k, v in result.items() if k != "affected_ids"}, "first_id": ids[0] if ids else None}


def replacement(raw, rows, names, model, variant):
    """Check the measured candidate column by ID before using it as a reference slot."""
    other, order = validate(pq.read_table(pa.BufferReader(raw), filters=[("variant", "=", variant)]))
    if model not in names or order != names or len(rows) != len(other):
        raise ValueError("incompatible model order or row count for the replacement")
    slot = names.index(model)
    records = []
    for old, new in zip(rows, other, strict=True):
        if (any(old[k] != new[k] for k in ("sample_id", "gold", "choices", "baseline"))
                or deployed(old, [slot]) != new["candidate"]):
            raise ValueError("the alternative variant does not replace exactly the specified model")
        records.append((new["sample_id"], new["candidate"][slot]))
    return slot, records


def run(path, variant, output, *, proofs=False, check=None, substitute=None):
    raw = path.read_bytes()
    table = pq.read_table(pa.BufferReader(raw), filters=[("variant", "=", variant)])
    rows, names = validate(table)
    measured = replacement(raw, rows, names, *substitute) if substitute else None
    if check is not None and (len(set(check)) != len(check) or not set(check).issubset(names)):
        raise ValueError("choose distinct model names from the panel")
    proposals = evaluate(table, rows, names)
    target = output / "policies.parquet"
    pq.write_table(pa.Table.from_pylist(proposals, schema=SCHEMA), target, compression="zstd")
    payload = target.read_bytes()
    external = pq.read_table(pa.BufferReader(payload)).to_pylist()
    if external != proposals:
        raise ValueError("the written policy table differs from the choices")
    entries = [(p["slots"], p["affected_ids"]) for p in external]
    clean = [slots for slots, ids in entries if not ids]
    size = min(map(len, clean))
    least = [p for p in clean if len(p) == size]
    report = {
        "variant": variant, "models": names, "questions": len(rows), "policy_count": len(external),
        "passing_slots": clean, "minimum_slots": least,
        "minimum_models": [[names[i] for i in p] for p in least],
        "default": summarize(external[0]),
        "questions_sha256": hashlib.sha256(raw).hexdigest(),
        "policies_sha256": hashlib.sha256(payload).hexdigest(),
    }
    if check is not None:
        mask = sum(1 << names.index(name) for name in check)
        report["checked"] = summarize(external[mask])
    if measured:
        report["replacement"] = {"model": substitute[0], "variant": substitute[1], "slot": measured[0]}
    if proofs:
        report["certificate"] = certify(rows, names, entries, clean, least, output / "proof", substitute=measured)
    (output / "report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path, help="questions.parquet from arc_panel.py")
    parser.add_argument("--variant", required=True)
    parser.add_argument("--check", nargs="*", metavar="MODEL",
                        help="exit 1 for new unanimous errors after restoring these models, empty checks all defaults")
    parser.add_argument("--substitute", nargs=2, metavar=("MODEL", "VARIANT"),
                        help="verify a variant implementing one restored column with a third configuration")
    parser.add_argument("--certify", action="store_true", help="verify all policies with Lean and Nanoda")
    parser.add_argument("--output", type=Path, help="new private directory for the policy table and proof")
    args = parser.parse_args()

    def audit(out):
        return run(args.path, args.variant, out, proofs=args.certify, check=args.check, substitute=args.substitute)

    try:
        if args.output:
            args.output.mkdir(mode=0o700)
            result = audit(args.output)
        else:
            with TemporaryDirectory() as tmp:
                result = audit(Path(tmp))
    except (OSError, ValueError, RuntimeError, TypeError, LookupError, OverflowError, pa.ArrowException, duckdb.Error) as exc:
        parser.exit(2, f"rollout: {exc}\n")
    print(json.dumps(result, indent=2))
    return int(args.check is not None and result["checked"]["new_wrong"] > 0)


if __name__ == "__main__":
    raise SystemExit(main())

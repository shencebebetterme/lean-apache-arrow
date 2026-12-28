#!/usr/bin/env python3
"""Replay a pair of negative and repaired generation exports using Lean, PyArrow and DuckDB."""

from __future__ import annotations

import argparse
import json
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

import duckdb
import pyarrow as pa
import pyarrow.parquet as pq

if __package__:
    from .keyed import check_files
else:
    from keyed import check_files


# DuckDB lists are one-based. The longer list controls the scan, so both
# strict prefixes are observable. A missing suffix is distinct from zero.
SQL = """
WITH
source AS (
    SELECT sample_id, file_row_number AS src_pos, tokens AS a
    FROM read_parquet(?, file_row_number = true)
),
candidate AS (
    SELECT sample_id, file_row_number AS dst_pos, tokens AS b
    FROM read_parquet(?, file_row_number = true)
),
aligned AS (
    SELECT sample_id, src_pos, dst_pos, a, b
    FROM source FULL OUTER JOIN candidate USING (sample_id)
)
SELECT src_pos, dst_pos, sample_id, k - 1, len(a), len(b), a[k], b[k]
FROM aligned, LATERAL (
    SELECT min(i) AS k
    FROM range(1, greatest(len(a), len(b)) + 1) AS r(i)
    WHERE a[i] IS DISTINCT FROM b[i]
) AS delta
ORDER BY src_pos
"""


def fixtures(root: Path) -> None:
    """Small deterministic exports. No model or network required."""
    # A visible 99 plays the role of EOS. ID 3 hits a replacement before
    # its shorter sequence ends, so it is not a strict-prefix event.
    expected = [[10, 11, 12, 13, 14, 15, 99], [0, 99], [], [7, 8, 99], [99], []]
    expected += [[i, 0, 99] for i in range(6, 18)]
    raw = [[10, 11, 12, 13, 14, 16, 15, 99], [0], [0], [7, 99], [], []] + expected[6:]
    for name, rows in (("reference", expected), ("raw", raw), ("repaired", expected)):
        ids = list(range(len(rows)))
        if name != "reference":
            ids.reverse()
        table = pa.table({
            "sample_id": pa.array(ids, pa.int64()),
            "tokens": pa.array([rows[i] for i in ids], pa.list_(pa.int32())),
        })
        pq.write_table(table, root / f"{name}.parquet", row_group_size=7)


def sql_check(db, expected, actual, result):
    rows = db.execute(SQL, [str(expected), str(actual)]).fetchall()
    lean = result["lean"]
    tokens = lean["tokens"]
    if (len(rows) != result["input_rows"] or len(rows) != result["candidate_rows"]
            or [r[0] for r in rows] != list(range(len(rows)))
            or [r[1] for r in rows] != lean["take_indices"]
            or sum(r[4] for r in rows) != tokens["expected_count"]
            or sum(r[5] for r in rows) != tokens["actual_count"]):
        raise ValueError("DuckDB and Lean disagree on request alignment or token totals")
    changed = [r for r in rows if r[3] is not None]
    columns = ("row", "candidate_row", "id", "index", "expected_length", "actual_length", "expected", "actual")
    for note, row in zip(tokens["changes"], changed, strict=True):
        if tuple(note[k] for k in columns) != row:
            raise ValueError("DuckDB and Lean disagree on an earliest token divergence")
    if [r[0] for r in changed] != lean["diff"]["rows"]:
        raise ValueError("DuckDB and Lean disagree on the set of changed requests")
    if "certificate" in result and result["certificate"]["tokens"]["changes"] != tokens["changes"]:
        raise ValueError("certificate did not cover the DuckDB differences")


def run(source: Path | None, out: Path, certify: bool, trace: bool):
    if source is None:
        fixtures(out)
        source = out
    reference = source / "reference.parquet"
    report = {"pyarrow": pa.__version__, "duckdb": duckdb.__version__, "synthetic": source == out}
    with duckdb.connect(config={"threads": 2}) as db:
        for name in ("raw", "repaired"):
            path = source / f"{name}.parquet"
            result = check_files(
                reference, [path], id_column="sample_id", column="tokens",
                tokens=True, trace=True, diff_limit=2**63-1, take_indices=True,
                certificate_dir=out / f"proof-{name}" if certify else None,
            )
            lean = result["lean"]
            if "diff" not in lean:
                raise ValueError(f"{name} rejected: {lean['error']['code']}")
            sql_check(db, reference, path, result)
            if result["ok"] != (name == "repaired"):
                raise ValueError(f"{name} failed the expected control outcome")
            t = lean["tokens"]
            counts = {k: v for k, v in t.items() if k.endswith("_count")}
            histogram = dict(sorted(Counter(d["index"] for d in t["changes"]).items()))
            first = t["first"]
            if first and not trace:
                first = {k: v for k, v in first.items() if k not in {"id", "expected", "actual"}}
            report[name] = {
                "requests": result["input_rows"], "moved": lean["moved_count"],
                "changed": lean["diff"]["mismatch_count"], **counts,
                "first_index_histogram": histogram, "first": first,
            }
            if certify:
                c = result["certificate"]
                report[name]["proof"] = {"roots": len(c["roots"]), "declarations": c["declarations"],
                                         "proof_sha256": c["proof_sha256"], "snapshot_sha256": c["snapshot_sha256"]}
    if report["synthetic"]:
        raw = report["raw"]
        if (raw["changed"], raw["first_index_histogram"], raw["substitution_count"],
                raw["early_stop_count"], raw["extra_suffix_count"]) != (5, {0: 2, 1: 2, 5: 1}, 2, 2, 1):
            raise ValueError("the synthetic control did not produce the intended three event classes")
    (out / "comparison.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path,
                        help="directory with reference.parquet, raw.parquet and repaired.parquet (default: demo)")
    parser.add_argument("--output", type=Path, help="new private directory for the report and optional proofs")
    parser.add_argument("--certify", action="store_true", help="replay both complete certificates with Nanoda")
    parser.add_argument("--trace", action="store_true", help="show the first changed ID and token pair")
    args = parser.parse_args()
    try:
        if args.output is None:
            with TemporaryDirectory() as tmp:
                result = run(args.input, Path(tmp), args.certify, args.trace)
        else:
            args.output.mkdir(mode=0o700)
            result = run(args.input, args.output, args.certify, args.trace)
    except (OSError, ValueError, LookupError, pa.ArrowException, RuntimeError, duckdb.Error) as exc:
        parser.exit(2, f"generation demo: {exc}\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

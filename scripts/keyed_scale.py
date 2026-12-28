#!/usr/bin/env python3
"""Build Parquet partitions and check every moved ID and changed prediction."""

import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import duckdb
import pyarrow as pa

if __package__:
    from .keyed import check_files
else:
    from keyed import check_files


def compare(rows: int, partitions: int) -> dict:
    """Exercise large integer IDs, legitimate nulls and a known sparse mutation."""
    if not 1 <= partitions <= rows:
        raise ValueError("require at least one partition and one row per partition")
    with duckdb.connect(config={"threads": 2}) as db, TemporaryDirectory() as tmp:
        directory = Path(tmp)
        expected = directory / "expected.parquet"
        db.execute("""
            COPY (
              SELECT i AS source_row, 9007199254740993 + 17 * i AS sample_id,
                     CASE WHEN i % 101 = 0 THEN NULL ELSE (i % 77)::TINYINT END AS label
              FROM range(?) AS t(i)
              ORDER BY source_row
            ) TO ? (FORMAT PARQUET)
        """, [rows, str(expected)])
        paths = []
        for part in reversed(range(partitions)):
            path = directory / f"worker-{part}.parquet"
            db.execute("""
                COPY (
                  SELECT sample_id AS request_id,
                         (CASE WHEN source_row % 10007 = 0 THEN coalesce(label, -1) + 1
                               ELSE label END)::INTEGER AS prediction
                  FROM read_parquet(?)
                  WHERE source_row % ? = ?
                  ORDER BY source_row DESC
                ) TO ? (FORMAT PARQUET)
            """, [str(expected), partitions, part, str(path)])
            paths.append(path)

        # DuckDB reads the actual files. Source row numbers are explicit so
        # neither output ordering nor NULL semantics depend on the join plan.
        changed = [r[0] for r in db.execute("""
            SELECT e.source_row
            FROM read_parquet(?) AS e FULL OUTER JOIN read_parquet(?) AS p
              ON e.sample_id = p.request_id
            WHERE e.sample_id IS NULL OR p.request_id IS NULL
              OR e.label IS DISTINCT FROM p.prediction
            ORDER BY e.source_row
        """, [str(expected), [str(p) for p in paths]]).fetchall()]
        if changed != list(range(0, rows, 10007)):
            raise AssertionError("DuckDB join did not recover the injected row positions")
        order = (i for k in reversed(range(partitions))
                 for i in reversed(range(k, rows, partitions)))
        moved = sum(i != j for i, j in enumerate(order))
        report = check_files(expected, paths, id_column="sample_id", column="label",
                             candidate_id="request_id", candidate_column="prediction",
                             diff_limit=rows, summary=True)
        lean = report["lean"]
        if (lean["diff"]["rows"] != changed or lean["diff"]["mismatch_count"] != len(changed)
                or lean["moved_count"] != moved):
            raise AssertionError("Lean and DuckDB disagree on the aligned Parquet rows")
        return {
            "rows": rows, "partitions": partitions, "pyarrow": pa.__version__, "duckdb": duckdb.__version__,
            "moved_count": moved, "mismatch_count": len(changed), "first_rows": changed[:5],
            "all_indices_checked": True,
        }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", type=int, default=100_000)
    parser.add_argument("--partitions", type=int, default=8)
    args = parser.parse_args()
    print(json.dumps(compare(args.rows, args.partitions), indent=2))


if __name__ == "__main__":
    main()

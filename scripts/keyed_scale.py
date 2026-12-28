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


# Fixed SQL fragments. IDs exceed 2^53, lengths vary from 1 to 31 and
# every injected token change occurs at or just after the final token.
SCALAR = "CASE WHEN i % 101 = 0 THEN NULL ELSE (i % 77)::TINYINT END"
CHANGE_SCALAR = """
    (CASE WHEN source_row % 10007 = 0 THEN coalesce(label, -1) + 1
          ELSE label END)::INTEGER
"""
LISTS = "list_transform(range(i % 31 + 1), lambda j : ((i + j) % 151646)::INTEGER)"
CHANGE_LIST = """
    CASE WHEN source_row % 997 <> 0 THEN tokens
         WHEN source_row % 3 = 0 THEN list_append(tokens, 0)
         WHEN source_row % 3 = 1 THEN tokens[1:len(tokens)-1]
         ELSE list_append(tokens[1:len(tokens)-1], tokens[-1] + 1)
    END
"""

# Scan only unequal rows after a full join and exact list comparison.
TOKEN_DIFF = """
    SELECT source_row, k-1, len(a), len(b),
           CASE WHEN a[k] IS NULL THEN 'extra_suffix'
                WHEN b[k] IS NULL THEN 'early_stop'
                ELSE 'substitution'
           END
    FROM mismatches, LATERAL (
        SELECT min(j) AS k
        FROM range(1, greatest(len(a), len(b)) + 1) AS t(j)
        WHERE a[j] IS DISTINCT FROM b[j]
    ) AS delta
    ORDER BY source_row
"""


def compare(rows: int, partitions: int, *, tokens: bool = False) -> dict:
    """Exercise large integer IDs and known sparse changes across worker shards."""
    if not 1 <= partitions <= rows:
        raise ValueError("require at least one partition and one row per partition")
    column, source, mutate, interval = (
        ("tokens", LISTS, CHANGE_LIST, 997) if tokens else ("label", SCALAR, CHANGE_SCALAR, 10007)
    )
    with duckdb.connect(config={"threads": 2}) as db, TemporaryDirectory() as tmp:
        directory = Path(tmp)
        expected = directory / "expected.parquet"
        db.execute(f"""
            COPY (
              SELECT i AS source_row, 9007199254740993 + 17 * i AS sample_id, {source} AS {column}
              FROM range(?) AS t(i)
              ORDER BY source_row
            ) TO ? (FORMAT PARQUET)
        """, [rows, str(expected)])
        paths = []
        for part in reversed(range(partitions)):
            path = directory / f"worker-{part}.parquet"
            db.execute(f"""
                COPY (
                  SELECT sample_id AS request_id, {mutate} AS prediction
                  FROM read_parquet(?)
                  WHERE source_row % ? = ?
                  ORDER BY source_row DESC
                ) TO ? (FORMAT PARQUET)
            """, [str(expected), partitions, part, str(path)])
            paths.append(path)

        # Use actual Parquet files, including complete unmatched rows.
        project = TOKEN_DIFF if tokens else "SELECT source_row FROM mismatches ORDER BY source_row"
        differences = db.execute(f"""
            WITH mismatches AS (
                SELECT e.source_row, e.{column} AS a, p.prediction AS b
                FROM read_parquet(?) AS e FULL OUTER JOIN read_parquet(?) AS p
                  ON e.sample_id = p.request_id
                WHERE e.sample_id IS NULL OR p.request_id IS NULL
                  OR e.{column} IS DISTINCT FROM p.prediction
            )
            {project}
        """, [str(expected), [str(p) for p in paths]]).fetchall()
        changed = [r[0] for r in differences]
        if changed != list(range(0, rows, interval)):
            raise AssertionError("DuckDB join did not recover the injected row positions")
        order = (i for k in reversed(range(partitions))
                 for i in reversed(range(k, rows, partitions)))
        moved = 0
        positions = {}
        for j, i in enumerate(order):
            moved += i != j
            if i % interval == 0:
                positions[i] = j
        report = check_files(expected, paths, id_column="sample_id", column=column,
                             candidate_id="request_id", candidate_column="prediction",
                             diff_limit=rows, summary=True, tokens=tokens)
        lean = report["lean"]
        if (lean["diff"]["rows"] != changed or lean["diff"]["mismatch_count"] != len(changed)
                or lean["moved_count"] != moved):
            raise AssertionError("Lean and DuckDB disagree on the aligned Parquet rows")
        result = {
            "rows": rows, "partitions": partitions, "pyarrow": pa.__version__, "duckdb": duckdb.__version__,
            "moved_count": moved, "mismatch_count": len(changed), "first_rows": changed[:5],
            "all_indices_checked": True,
        }
        if tokens:
            fields = ("row", "index", "expected_length", "actual_length", "kind")
            stats = lean["tokens"]
            for d, sql in zip(stats["changes"], differences, strict=True):
                if tuple(d[k] for k in fields) != sql or d["candidate_row"] != positions[sql[0]]:
                    raise AssertionError("incorrect earliest token, request lengths or worker position")
            added, removed, replaced = (sum(i % 3 == tag for i in changed) for tag in range(3))
            total = sum(i % 31 + 1 for i in range(rows))
            counts = {"expected_count": total, "actual_count": total + added - removed,
                      "early_stop_count": removed, "extra_suffix_count": added, "substitution_count": replaced}
            if {k: stats[k] for k in counts} != counts:
                raise AssertionError("incorrect token or event counts")
            result["tokens"] = counts
        return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", type=int, default=100_000)
    parser.add_argument("--partitions", type=int, default=8)
    parser.add_argument("--tokens", action="store_true", help="inject substitutions and both strict prefix cases")
    args = parser.parse_args()
    print(json.dumps(compare(args.rows, args.partitions, tokens=args.tokens), indent=2))


if __name__ == "__main__":
    main()

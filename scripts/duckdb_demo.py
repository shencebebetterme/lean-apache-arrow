#!/usr/bin/env python3
"""Check a SQL slice and three deliberately changed projections on real Parquet outputs."""

from pathlib import Path
from tempfile import TemporaryDirectory

import duckdb
import pyarrow as pa
import pyarrow.parquet as pq
from audit import check_candidate
from make_demo import batch

# Fixed queries on synthetic data. A projection may preserve the output row
# count while losing the distinction between null and an ordinary default.
QUERIES = [
    ("slice", "event, tokens, ready", {}),
    ("string default", "coalesce(event, '') AS event, tokens, ready", {"event": 1}),
    ("list default", "event, coalesce(tokens, []::SMALLINT[]) AS tokens, ready", {"tokens": 2}),
    ("bool default", "event, tokens, coalesce(ready, false) AS ready", {"ready": 0}),
]


def main() -> None:
    base = batch()
    table = pa.Table.from_batches([base.slice(0, 8), base.slice(8)]).append_column(
        "row_id", pa.array(range(len(base)))
    )
    columns = ("event", "tokens", "ready")
    print(f"DuckDB {duckdb.__version__} | PyArrow {pa.__version__} | ORDER BY row_id LIMIT 3 OFFSET 7")
    print(f"{'projection':<18} {'event':<10} {'tokens':<10} ready")
    with duckdb.connect(config={"threads": 2}) as db, TemporaryDirectory() as tmp:
        db.register("events", table)
        for i, (name, projection, expected_differences) in enumerate(QUERIES):
            path = Path(tmp) / f"query-{i}.parquet"
            sql = f"SELECT {projection} FROM events ORDER BY row_id LIMIT 3 OFFSET 7"
            db.execute(f"COPY ({sql}) TO ? (FORMAT PARQUET)", [str(path)])
            result = pq.read_table(path)
            differences = {}
            for key in columns:
                report = check_candidate(table[key], [(7, 3)], result[key], summary=True, diff_limit=1)
                diff = report["lean"]["diff"]
                if diff["mismatch_count"] != int(key in expected_differences):
                    raise AssertionError(f"{name} unexpected mismatch count for {key}: {diff}")
                if not report["ok"]:
                    differences[key] = diff["rows"][0]
            if differences != expected_differences:
                raise AssertionError(f"{name} expected {expected_differences} but got {differences}")
            outcomes = [f"row {differences[k]}" if k in differences else "match" for k in columns]
            print(f"{name:<18} {outcomes[0]:<10} {outcomes[1]:<10} {outcomes[2]}")
    print("All 12 column comparisons matched the expected outcomes.")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Write a tiny, reproducible two-batch Arrow IPC file without external data."""

import argparse
from pathlib import Path

import pyarrow as pa


def batch() -> pa.RecordBatch:
    return pa.record_batch(
        {
            "event": pa.array(["start", "read", None, "write", "sync", "ok", "retry", "A", None, "", "终"]),
            "tokens": pa.array(
                [[1, None], [], None, [8], [0], [3], [-2], [7, None], [], None, [256]],
                type=pa.list_(pa.int16()),
            ),
            "ready": pa.array([True, None, False, True, False, None, True, None, False, True, True]),
        }
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--correct", type=Path, help="write a correct slice as Parquet")
    parser.add_argument("--wrong-mask", type=Path, help="write a deliberate null/empty regression")
    args = parser.parse_args()
    data = batch()
    with args.output.open("xb") as stream, pa.ipc.new_file(stream, data.schema) as writer:
        writer.write_batch(data)
        writer.write_batch(data.slice(2, 7))
    for path, wrong in ((args.correct, False), (args.wrong_mask, True)):
        if path is not None:
            import pyarrow.parquet as pq

            rows = data.column("event").slice(7, 3).to_pylist()
            if wrong:
                rows[1] = ""
            with path.open("xb") as stream:
                pq.write_table(pa.table({"event": rows}), stream, row_group_size=2)


if __name__ == "__main__":
    main()

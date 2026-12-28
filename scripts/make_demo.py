#!/usr/bin/env python3
"""Write a tiny, reproducible two-batch Arrow IPC file without external data."""
import argparse
from pathlib import Path

import pyarrow as pa


def batch() -> pa.RecordBatch:
    return pa.record_batch({
        "event": pa.array(["start", "read", None, "write", "sync", "ok", "retry", "A", None, "", "终"]),
        "tokens": pa.array([[1, None], [], None, [8], [0], [3], [-2], [7, None], [], None, [256]],
                           type=pa.list_(pa.int16())),
        "ready": pa.array([True, None, False, True, False, None, True, None, False, True, True]),
    })


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    data = batch()
    with args.output.open("xb") as stream:
        with pa.ipc.new_file(stream, data.schema) as writer:
            writer.write_batch(data)
            writer.write_batch(data.slice(2, 7))


if __name__ == "__main__":
    main()

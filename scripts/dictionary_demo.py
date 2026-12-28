#!/usr/bin/env python3
"""Replay a dictionary replacement in Arrow IPC and check three downstream outputs."""

import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

import pyarrow as pa
import pyarrow.compute as pc
import pyarrow.parquet as pq

from audit import check_array, check_candidate, select


def write_stream(path, batches):
    with pa.ipc.new_stream(str(path), pa.schema([("label", batches[0].type)])) as writer:
        for array in batches:
            writer.write_batch(pa.record_batch([array], names=["label"]))


def read(path):
    with pa.memory_map(str(path), "r") as file:
        return select(file, "label", None, 3)


def index_words(column):
    return [i for chunk in column.chunks for i in chunk.indices.to_pylist()]


def demonstrate(folder):
    # The second batch gives keys 0 and 1 different meanings.
    a = pa.DictionaryArray.from_arrays(
        pa.array([0, 1, None, 2, 3], type=pa.int8()), ["red", "blue", None, ""]
    )
    b = pa.DictionaryArray.from_arrays(
        pa.array([0, 1, 0, 2, None], type=pa.int8()), ["blue", "red", None, ""]
    )
    write_stream(folder / "labels.stream", [a, b])
    source = read(folder / "labels.stream")
    if source.num_chunks != 2 or source.chunk(0).dictionary.equals(source.chunk(1).dictionary):
        raise AssertionError("the stream should replace its dictionary between batches")
    steps = [(1, 8)]
    report = check_array(source, steps, trace=True)
    counts = report["lean"]
    if (counts["null_count"], counts["decoded_null_count"]) != (1, 3):
        raise AssertionError("null index and null dictionary entry were conflated")
    print(f"PyArrow {pa.__version__} | IPC stream | two dictionaries | eight selected rows")
    print("One null index and two references to a null entry give three decoded nulls.")

    # Merge the dictionaries, remap keys, widen them and swap two dictionary entries.
    unified = pa.DictionaryArray.from_arrays(
        pa.array([1, None, 3, 2, 1, 0, 1, 3], type=pa.int16()), ["red", "blue", "", None]
    )
    write_stream(folder / "remapped.stream", [unified])
    plain = pc.dictionary_decode(source.slice(1, 8))
    pq.write_table(pa.table({"label": plain}), folder / "decoded.parquet", row_group_size=3)

    # Reusing the first dictionary with the second batch's original keys is wrong.
    stale = pa.DictionaryArray.from_arrays(b.indices.slice(0, 4), a.dictionary)
    write_stream(folder / "stale.stream", [a.slice(1), stale])
    for filename, rows in [("remapped.stream", []), ("decoded.parquet", []), ("stale.stream", [4, 5, 6])]:
        candidate = read(folder / filename)
        if filename == "stale.stream" and index_words(source.slice(1, 8)) != index_words(candidate):
            raise AssertionError("the stale output should keep the original index sequence")
        checked = check_candidate(source, steps, candidate, summary=True, diff_limit=3)
        diff = checked["lean"]["diff"]
        if checked["ok"] != (not rows) or diff != {
            "expected_length": 8, "actual_length": 8, "mismatch_count": len(rows), "rows": rows,
        }:
            raise AssertionError(f"{filename} unexpected comparison {diff}")
        print(f"{filename:<18} changed rows {diff['mismatch_count']}  indices {diff['rows']}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="save the four synthetic files in a new directory")
    args = parser.parse_args()
    if args.output is None:
        with TemporaryDirectory() as tmp:
            demonstrate(Path(tmp))
    else:
        args.output.mkdir()
        demonstrate(args.output)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Check a PyArrow array or a chunked file column against the Lean snapshot reader."""

from __future__ import annotations

import argparse
import itertools
import json
import os
import struct
import subprocess
import sys
from pathlib import Path

import pyarrow as pa
import pyarrow.compute as pc

ROOT = Path(__file__).resolve().parents[1]
EXE = ROOT / ".lake" / "build" / "bin" / "arrow-slice"


def buffer_hex(buffer: pa.Buffer | None) -> str:
    return "" if buffer is None else memoryview(buffer).hex()


def layout(ty: pa.DataType, *, top=True) -> str:
    if pa.types.is_string(ty) or pa.types.is_binary(ty):
        return "binary"
    if pa.types.is_large_string(ty) or pa.types.is_large_binary(ty):
        return "large_binary"
    if pa.types.is_boolean(ty):
        return "bool"
    if pa.types.is_integer(ty):
        return str(ty)
    if pa.types.is_dictionary(ty):
        if (
            not top or ty.ordered or not pa.types.is_signed_integer(ty.index_type)
            or layout(ty.value_type, top=False) not in {"binary", "large_binary"}
        ):
            raise ValueError(f"unsupported Arrow type {ty}")
        return "dictionary"
    if pa.types.is_list(ty) or pa.types.is_large_list(ty):
        # Even an IPC schema with zero record batches has a child type.
        layout(ty.value_type, top=False)
        return "list" if pa.types.is_list(ty) else "large_list"
    raise ValueError(f"unsupported Arrow type {ty}")


def column(array: pa.Array) -> dict:
    """Keep original byte buffers and physical offsets, including child offsets."""
    kind = layout(array.type)
    buffers = array.buffers()
    result = {
        "type": kind,
        "offset": array.offset,
        "length": len(array),
        "validity": None if buffers[0] is None else buffer_hex(buffers[0]),
    }
    if kind == "dictionary":
        result["data"] = buffer_hex(buffers[1])
        result["index_type"] = str(array.type.index_type)
        result["dictionary"] = column(array.dictionary)
    elif kind in {"binary", "large_binary"}:
        result["offsets"] = buffer_hex(buffers[1])
        result["data"] = buffer_hex(buffers[2])
    elif kind in {"list", "large_list"}:
        result["offsets"] = buffer_hex(buffers[1])
        result["child"] = column(array.values)
    else:
        result["data"] = buffer_hex(buffers[1])
    return result


def snapshot(array: pa.Array | pa.ChunkedArray, steps: list[tuple[int, int]]) -> dict:
    if sys.byteorder != "little":
        raise ValueError("only little-endian PyArrow buffers are supported")
    array.validate(full=True)
    if isinstance(array, pa.ChunkedArray):
        # No chunk means column() cannot enforce the supported profile.
        if array.num_chunks == 0:
            layout(array.type)
        return {"chunks": [column(chunk) for chunk in array.chunks], "slices": steps}
    return {"column": column(array), "slices": steps}


def normalized(value):
    if isinstance(value, bytes):
        return value.hex()
    if isinstance(value, str):
        return value.encode("utf-8").hex()
    if isinstance(value, list):
        return [normalized(item) for item in value]
    return value


def physical_buffers(array: pa.Array):
    # Dictionary storage is separate from the parent's index buffers.
    yield from array.buffers()
    if pa.types.is_dictionary(array.type):
        yield from array.dictionary.buffers()


def buffer_ids(array: pa.Array) -> tuple:
    return tuple(None if b is None else (b.address, b.size) for b in physical_buffers(array))


def value_type(ty: pa.DataType) -> pa.DataType:
    return ty.value_type if pa.types.is_dictionary(ty) else ty


def decoded(array: pa.Array | pa.ChunkedArray) -> pa.Array | pa.ChunkedArray:
    return pc.dictionary_decode(array) if pa.types.is_dictionary(array.type) else array


def null_counts(array, logical, *, descriptors=True):
    result = {"null_count": array.null_count}
    if descriptors and pa.types.is_dictionary(array.type):
        result["decoded_null_count"] = logical.null_count
    return result


def sliced(array: pa.Array, steps: list[tuple[int, int]]) -> pa.Array:
    """Check native addresses at each step, including the nested buffers."""
    ids = buffer_ids(array)
    for start, count in steps:
        array = array.slice(start, count)
        if buffer_ids(array) != ids:
            raise ValueError("PyArrow buffer identity changed during slicing")
    return array


def trace_rows(array: pa.Array) -> list[dict]:
    """Independent trace using struct for byte addresses and PyArrow for validity."""
    buffers = array.buffers()
    kind = layout(array.type)
    result = []
    if kind == "dictionary":
        # A valid index may reference a null. Read index validity separately.
        validity = array.indices.is_valid().to_pylist()
        entries = trace_rows(array.dictionary)
    else:
        validity = array.is_valid().to_pylist()
    for j, valid in enumerate(validity):
        i = j + array.offset
        bit = list(divmod(i, 8))
        row = {"index": i, "valid": valid, "validity_bit": bit if buffers[0] is not None else None}
        if kind in {"binary", "large_binary", "list", "large_list"}:
            width, fmt = (8, "<qq") if kind.startswith("large") else (4, "<ii")
            start, end = struct.unpack_from(fmt, buffers[1], i * width)
            if kind.endswith("list"):
                base = array.values.offset
                row.update(children=[start, end], physical_children=[base + start, base + end])
            else:
                row["bytes"] = [start, end]
        elif kind == "dictionary":
            width = array.type.index_type.byte_width
            lo, hi = i * width, (i + 1) * width
            entry = None
            if valid:
                key = int.from_bytes(memoryview(buffers[1])[lo:hi], "little", signed=True)
                entry = entries[key]
            row.update(bytes=[lo, hi], dictionary=entry, decoded_valid=valid and entry["valid"])
        elif kind == "bool":
            row["value_bit"] = bit
        else:
            width = array.type.byte_width
            row["bytes"] = [i * width, (i + 1) * width]
        result.append(row)
    return result


def expected(array: pa.Array, *, summary=False, trace=False) -> dict:
    logical = decoded(array)
    reference = {"ok": True, "offset": array.offset, "length": len(array), **null_counts(array, logical)}
    if not summary:
        reference["values"] = normalized(logical.to_pylist())
    if trace:
        reference["trace"] = trace_rows(array)
    return reference


def project(array: pa.ChunkedArray, selected: range) -> list[pa.Array]:
    """Intersect a global interval with the original chunk boundaries."""
    origin = 0
    result = []
    for part in array.chunks:
        first = min(len(part), max(0, selected.start - origin))
        last = min(len(part), max(0, selected.stop - origin))
        result.append(part.slice(first, last - first))
        origin += len(part)
    return result


def expected_chunks(
    array: pa.ChunkedArray, steps: list[tuple[int, int]], *, summary=False, trace=False
) -> dict:
    # PyArrow may drop empty descriptors, so compare only non-empty native chunks.
    def visible(chunks):
        return [(chunk.offset, len(chunk), buffer_ids(chunk)) for chunk in chunks if len(chunk)]

    selected = range(len(array))
    native = array
    for start, count in steps:
        native = native.slice(start, count)
        selected = selected[start : start + count]
        if visible(native.chunks) != visible(project(array, selected)):
            raise ValueError("native ChunkedArray slice changed nonempty physical chunks")
    parts = project(array, selected)
    logical = decoded(native)
    reference = {
        "ok": True,
        "offset": selected.start,
        "length": len(native),
        **null_counts(native, logical, descriptors=array.num_chunks > 0),
        "chunks": [[chunk.offset, len(chunk)] for chunk in parts],
    }
    if not summary:
        reference["values"] = normalized(logical.to_pylist())
    if trace:
        reference["trace"] = [
            {**row, "chunk": i} for i, part in enumerate(parts) for row in trace_rows(part)
        ]
    return reference


def compare(reference: dict, actual: dict) -> None:
    if not actual.get("ok"):
        raise ValueError(f"Lean rejected the snapshot: {actual.get('error')}")
    for key in reference.keys() | actual.keys():
        if (
            key not in reference
            or key not in actual
            or json.dumps(reference[key], sort_keys=True) != json.dumps(actual[key], sort_keys=True)
        ):
            raise ValueError(f"PyArrow and Lean disagree on {key}")


def validate_limit(limit: int | None) -> None:
    if limit is not None and (type(limit) is not int or not 0 <= limit < 1 << 63):
        raise ValueError("diff_limit must be a nonnegative signed 64-bit integer")


def run(snapshot_data: dict, *, summary=False, trace=False, diff_limit: int | None = None) -> dict:
    command = [EXE]
    if diff_limit is not None:
        validate_limit(diff_limit)
        command.extend(["--diff-limit", str(diff_limit)])
    if summary:
        command.append("--summary")
    if trace:
        command.append("--trace")
    process = subprocess.run(
        command, input=json.dumps(snapshot_data), text=True, capture_output=True, check=False
    )
    if process.returncode not in (0, 1):
        raise ValueError(f"arrow-slice exited {process.returncode}: {process.stderr.strip()}")
    return json.loads(process.stdout)


def save_snapshot(data: dict, save: Path | None) -> None:
    if save is not None:
        # Save only by explicit request. Snapshots include out-of-view and masked bytes.
        fd = os.open(save, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
        with os.fdopen(fd, "w", encoding="utf-8") as out:
            json.dump(data, out, indent=2)
            out.write("\n")


def check_array(
    array: pa.Array | pa.ChunkedArray,
    steps: list[tuple[int, int]],
    *,
    summary=False,
    trace=False,
    save: Path | None = None,
) -> dict:
    data = snapshot(array, steps)
    save_snapshot(data, save)
    result = run(data, summary=summary, trace=trace)
    if isinstance(array, pa.ChunkedArray):
        compare(expected_chunks(array, steps, summary=summary, trace=trace), result)
        parts = array.chunks
    else:
        compare(expected(sliced(array, steps), summary=summary, trace=trace), result)
        parts = [array]
    return {
        "ok": True,
        "pyarrow": pa.__version__,
        "type": str(array.type),
        "input_rows": len(array),
        "input_chunks": len(parts),
        "input_buffer_bytes": sum(b.size for part in parts for b in physical_buffers(part) if b is not None),
        "slices": steps,
        "pyarrow_addresses_unchanged": True,
        "compared": "metadata" if summary else "metadata_and_values",
        "lean": result,
    }


def check_candidate(
    array: pa.Array | pa.ChunkedArray,
    steps: list[tuple[int, int]],
    candidate: pa.Array | pa.ChunkedArray,
    *,
    summary=False,
    trace=False,
    diff_limit: int | None = None,
    save: Path | None = None,
) -> dict:
    """Check independently produced rows, allowing different chunk boundaries.

    Set diff_limit to count every mismatch and retain up to that many row
    indices in report["lean"]["diff"]. Zero preserves the first witness.
    """
    validate_limit(diff_limit)
    if value_type(array.type) != value_type(candidate.type):
        raise ValueError(f"incompatible Arrow types {array.type} and {candidate.type}")
    data = snapshot(array, steps)
    data["candidate"] = snapshot(candidate, [])
    del data["candidate"]["slices"]
    save_snapshot(data, save)
    result = run(data, summary=summary, trace=trace, diff_limit=diff_limit)
    if isinstance(array, pa.ChunkedArray):
        reference = expected_chunks(array, steps)["values"]
    else:
        reference = normalized(decoded(sliced(array, steps)).to_pylist())
    actual = decoded(candidate)
    observed = normalized(actual.to_pylist())
    # A unique sentinel ensures a missing row differs from a present null.
    pairs = itertools.zip_longest(reference, observed, fillvalue=object())
    unequal = (i for i, (x, y) in enumerate(pairs) if x != y)
    mismatch = next(unequal, None)
    has_parts = not isinstance(candidate, pa.ChunkedArray) or candidate.num_chunks > 0
    expected_report = {
        "ok": True, "matches": True, "length": len(candidate),
        **null_counts(candidate, actual, descriptors=has_parts),
    }
    if diff_limit is not None:
        rows = []
        count = 0
        if mismatch is not None:
            for index in itertools.chain((mismatch,), unequal):
                if count < diff_limit:
                    rows.append(index)
                count += 1
        diff = {
            "expected_length": len(reference),
            "actual_length": len(observed),
            "mismatch_count": count,
            "rows": rows,
        }
        if json.dumps(result.get("diff"), sort_keys=True) != json.dumps(diff, sort_keys=True):
            raise ValueError("PyArrow and Lean disagree on the mismatch report")
        expected_report["diff"] = diff
    if mismatch is None:
        compare(expected_report, result)
    else:
        error = result.get("error", {})
        if result.get("ok") or error.get("code") != "row_mismatch" or error.get("row") != mismatch:
            raise ValueError("PyArrow and Lean disagree on the first mismatched row")
        for key, rows in (("expected", reference), ("actual", observed)):
            meta = error[key]
            if (summary or not trace) and "value" in meta:
                raise ValueError("unexpected value in the mismatch report")
            if meta["present"] != (mismatch < len(rows)):
                raise ValueError(f"PyArrow and Lean disagree on {key} row presence")
            if mismatch < len(rows):
                if meta["null"] != (rows[mismatch] is None):
                    raise ValueError(f"PyArrow and Lean disagree on {key} row validity")
                if trace and not summary and meta["value"] != rows[mismatch]:
                    raise ValueError(f"PyArrow and Lean disagree on {key} row contents")
    return {
        "ok": result["ok"],
        "pyarrow": pa.__version__,
        "type": str(array.type),
        "input_rows": len(array),
        "candidate_rows": len(candidate),
        "slices": steps,
        "compared": "candidate_values",
        "lean": result,
    }


def select(
    source: pa.NativeFile, name: str, index: int | None, batch_size: int
) -> pa.Array | pa.ChunkedArray:
    """Read one record batch, or keep every selected batch as a separate chunk."""
    magic = source.read_at(6, 0)
    stream = False
    if magic.startswith(b"PAR1"):
        import pyarrow.parquet as pq

        reader = pq.ParquetFile(source)
        batches = reader.iter_batches(columns=[name], batch_size=batch_size)
        schema = reader.schema_arrow
    elif magic.startswith(b"ARROW1"):
        reader = pa.ipc.open_file(source)
        if index is not None:
            if index >= reader.num_record_batches:
                raise ValueError(f"batch {index} is out of range")
            return reader.get_batch(index).column(name)
        batches = (reader.get_batch(i) for i in range(reader.num_record_batches))
        schema = reader.schema
    elif magic.startswith(b"FEA1"):
        from pyarrow import feather

        table = feather.read_table(source, columns=[name])
        batches = table.to_batches(max_chunksize=batch_size)
        schema = table.schema
    else:
        stream = True
        batches = pa.ipc.open_stream(source)
        schema = batches.schema
    if index is None:
        ty = schema.field(name).type
        layout(ty)
        result = pa.chunked_array([batch.column(name) for batch in batches], type=ty)
        if stream and source.tell() != source.size():
            raise ValueError("trailing bytes after IPC stream, supply each partition separately")
        if magic.startswith(b"PAR1") and len(result) != reader.metadata.num_rows:
            raise ValueError("incomplete Parquet column")
        return result
    for i, batch in enumerate(batches):
        if i == index:
            return batch.column(name)
    raise ValueError(f"batch {index} is out of range")


def nonnegative(s: str) -> int:
    n = int(s)
    if not 0 <= n < 1 << 63:
        raise argparse.ArgumentTypeError("expected a nonnegative signed 64-bit integer")
    return n


def pair(s: str) -> tuple[int, int]:
    try:
        start, count = s.split(":")
        return nonnegative(start), nonnegative(count)
    except ValueError as exc:
        raise argparse.ArgumentTypeError("expected START:COUNT") from exc


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, help="IPC file/stream, Feather or Parquet")
    parser.add_argument("--column", required=True, help="top-level column name")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--batch", type=nonnegative, default=0, help="zero-based batch index")
    group.add_argument(
        "--all-batches",
        action="store_true",
        help="load the entire column and slice across batch boundaries",
    )
    parser.add_argument("--batch-size", type=nonnegative, default=65536, help="Parquet or Feather v1")
    parser.add_argument(
        "--slice",
        dest="steps",
        action="append",
        type=pair,
        default=[],
        metavar="START:COUNT",
        help="relative to the previous slice, repeatable",
    )
    parser.add_argument(
        "--candidate", type=Path, help="compare with the entire named column in a second file"
    )
    parser.add_argument("--candidate-column", help="override the column name for the second file")
    parser.add_argument(
        "--diff-limit",
        type=nonnegative,
        metavar="N",
        help="count all candidate mismatches and list the first N row numbers (0 keeps only the first witness and counts)",
    )
    parser.add_argument(
        "--summary", action="store_true", help="omit values, candidate comparisons still read both sides"
    )
    parser.add_argument(
        "--trace",
        action="store_true",
        help="check physical addresses or reveal details of the first mismatch",
    )
    parser.add_argument("--save", type=Path, help="save ALL raw buffers to a new private snapshot file")
    args = parser.parse_args()
    if not EXE.is_file():
        parser.error("run lake build in lean-apache-arrow first")
    if args.batch_size < 1:
        parser.error("--batch-size must be positive")
    if args.candidate_column is not None and args.candidate is None:
        parser.error("--candidate-column requires --candidate")
    if args.diff_limit is not None and args.candidate is None:
        parser.error("--diff-limit requires --candidate")
    try:
        with pa.memory_map(str(args.file), "r") as source:
            array = select(source, args.column, None if args.all_batches else args.batch, args.batch_size)
            if args.candidate is None:
                report = check_array(
                    array, args.steps, summary=args.summary, trace=args.trace, save=args.save
                )
            else:
                with pa.memory_map(str(args.candidate), "r") as target:
                    name = args.column if args.candidate_column is None else args.candidate_column
                    candidate = select(target, name, None, args.batch_size)
                    report = check_candidate(
                        array, args.steps, candidate, summary=args.summary, trace=args.trace,
                        diff_limit=args.diff_limit, save=args.save,
                    )
        print(json.dumps(report, separators=(",", ":")))
        return 0 if report["ok"] else 1
    except (ValueError, OSError, KeyError, IndexError, OverflowError, TypeError) as exc:
        print(f"audit: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())

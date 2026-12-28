#!/usr/bin/env python3
"""Check a real PyArrow array or file batch against the Lean snapshot reader."""

from __future__ import annotations

import argparse
import json
import os
import struct
import subprocess
import sys
from pathlib import Path

import pyarrow as pa

ROOT = Path(__file__).resolve().parents[1]
EXE = ROOT / ".lake" / "build" / "bin" / "arrow-slice"


def buffer_hex(buffer: pa.Buffer | None) -> str:
    return "" if buffer is None else memoryview(buffer).hex()


def layout(ty: pa.DataType) -> str:
    if pa.types.is_string(ty) or pa.types.is_binary(ty):
        return "binary"
    if pa.types.is_large_string(ty) or pa.types.is_large_binary(ty):
        return "large_binary"
    if pa.types.is_boolean(ty):
        return "bool"
    if pa.types.is_integer(ty):
        return str(ty)
    if pa.types.is_list(ty):
        return "list"
    if pa.types.is_large_list(ty):
        return "large_list"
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
    if kind in {"binary", "large_binary"}:
        result["offsets"] = buffer_hex(buffers[1])
        result["data"] = buffer_hex(buffers[2])
    elif kind in {"list", "large_list"}:
        result["offsets"] = buffer_hex(buffers[1])
        result["child"] = column(array.values)
    else:
        result["data"] = buffer_hex(buffers[1])
    return result


def snapshot(array: pa.Array, steps: list[tuple[int, int]]) -> dict:
    if sys.byteorder != "little":
        raise ValueError("only little-endian PyArrow buffers are supported")
    array.validate(full=True)
    return {"column": column(array), "slices": steps}


def normalized(value):
    if isinstance(value, bytes):
        return value.hex()
    if isinstance(value, str):
        return value.encode("utf-8").hex()
    if isinstance(value, list):
        return [normalized(item) for item in value]
    return value


def buffer_ids(array: pa.Array) -> tuple:
    return tuple(None if b is None else (b.address, b.size) for b in array.buffers())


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
    for j, valid in enumerate(array.is_valid().to_pylist()):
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
        elif kind == "bool":
            row["value_bit"] = bit
        else:
            width = array.type.byte_width
            row["bytes"] = [i * width, (i + 1) * width]
        result.append(row)
    return result


def expected(array: pa.Array, *, summary=False, trace=False) -> dict:
    reference = {"ok": True, "offset": array.offset, "length": len(array), "null_count": array.null_count}
    if not summary:
        reference["values"] = normalized(array.to_pylist())
    if trace:
        reference["trace"] = trace_rows(array)
    return reference


def compare(reference: dict, actual: dict) -> None:
    if not actual.get("ok"):
        raise ValueError(f"Lean rejected the snapshot: {actual.get('error')}")
    for key in reference.keys() | actual.keys():
        if key not in reference or key not in actual or json.dumps(
            reference[key], sort_keys=True
        ) != json.dumps(actual[key], sort_keys=True):
            raise ValueError(f"PyArrow and Lean disagree on {key}")


def run(snapshot_data: dict, *, summary=False, trace=False) -> dict:
    command = [EXE]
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


def check_array(array: pa.Array, steps: list[tuple[int, int]], *, summary=False, trace=False,
                save: Path | None = None) -> dict:
    data = snapshot(array, steps)
    if save is not None:
        # Save only by explicit request. Snapshots include out-of-view and masked bytes.
        fd = os.open(save, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
        with os.fdopen(fd, "w", encoding="utf-8") as out:
            json.dump(data, out, indent=2)
            out.write("\n")
    result = run(data, summary=summary, trace=trace)
    view = sliced(array, steps)
    compare(expected(view, summary=summary, trace=trace), result)
    return {
        "ok": True,
        "pyarrow": pa.__version__,
        "type": str(array.type),
        "input_rows": len(array),
        "input_buffer_bytes": sum(b.size for b in array.buffers() if b is not None),
        "slices": steps,
        "pyarrow_addresses_unchanged": True,
        "compared": "metadata" if summary else "metadata_and_values",
        "lean": result,
    }


def select(source: pa.NativeFile, name: str, index: int, batch_size: int) -> pa.Array:
    """Read exactly one record batch. Parquet batches use the selected batch size."""
    magic = source.read_at(6, 0)
    if magic.startswith(b"PAR1"):
        import pyarrow.parquet as pq

        reader = pq.ParquetFile(source)
        batches = reader.iter_batches(columns=[name], batch_size=batch_size)
    elif magic.startswith(b"ARROW1"):
        reader = pa.ipc.open_file(source)
        if index >= reader.num_record_batches:
            raise ValueError(f"batch {index} is out of range")
        return reader.get_batch(index).column(name)
    elif magic.startswith(b"FEA1"):
        import pyarrow.feather as feather

        batches = feather.read_table(source, columns=[name]).to_batches(max_chunksize=batch_size)
    else:
        batches = pa.ipc.open_stream(source)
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
    parser.add_argument("--batch", type=nonnegative, default=0, help="zero-based batch index")
    parser.add_argument("--batch-size", type=nonnegative, default=65536, help="Parquet or Feather v1")
    parser.add_argument("--slice", dest="steps", action="append", type=pair, default=[],
                        metavar="START:COUNT", help="relative to the previous slice, repeatable")
    parser.add_argument("--summary", action="store_true", help="compare metadata only")
    parser.add_argument("--trace", action="store_true", help="compare physical row addresses too")
    parser.add_argument("--save", type=Path, help="save ALL raw buffers to a new private snapshot file")
    args = parser.parse_args()
    if not EXE.is_file():
        parser.error("run lake build in lean-arrow first")
    if args.batch_size < 1:
        parser.error("--batch-size must be positive")
    try:
        with pa.memory_map(str(args.file), "r") as source:
            array = select(source, args.column, args.batch, args.batch_size)
            report = check_array(array, args.steps, summary=args.summary, trace=args.trace, save=args.save)
        print(json.dumps(report, separators=(",", ":")))
        return 0
    except (ValueError, OSError, KeyError, IndexError, OverflowError, TypeError) as exc:
        print(f"audit: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())

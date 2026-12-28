"""Independent PyArrow oracle for ID-aligned generated token lists."""

from __future__ import annotations

import itertools
import struct

import pyarrow as pa


def validate_layout(ty: pa.DataType) -> None:
    if not (pa.types.is_list(ty) or pa.types.is_large_list(ty)) or ty.value_type != pa.int32():
        raise ValueError(f"tokens require List or LargeList with an int32 child, got {ty}")


def invalid(expected: list, candidate: list) -> dict | None:
    for side, rows in (("expected", expected), ("candidate", candidate)):
        for i, row in enumerate(rows):
            if row is None:
                return {"code": "null_sequence", "side": side, "row": i}
            for j, token in enumerate(row):
                if token is None or token < 0:
                    return {"code": "null_token" if token is None else "negative_token",
                            "side": side, "row": i, "index": j}
    return None


def reference(ids: list, indices: list, expected: list, actual: list, rows: list) -> dict:
    """The candidate has already been gathered into expected ID order."""
    counts = {"substitution_count": 0, "early_stop_count": 0, "extra_suffix_count": 0}
    changes = []
    for i in rows:
        a, b = expected[i], actual[i]
        # Null tokens were rejected, so the default missing value unambiguously marks a suffix.
        j, x, y = next((k, x, y) for k, (x, y) in enumerate(itertools.zip_longest(a, b)) if x != y)
        kind = "early_stop" if y is None else ("extra_suffix" if x is None else "substitution")
        counts[kind + "_count"] += 1
        changes.append({
            "row": i, "candidate_row": indices[i], "id": ids[i], "index": j,
            "expected_length": len(a), "actual_length": len(b), "kind": kind,
            "expected": x, "actual": y,
        })
    return {
        "expected_count": sum(map(len, expected)), "actual_count": sum(map(len, actual)),
        **counts, "changes": changes, "first": changes[0] if changes else None,
    }


def _address(array, row: int, j: int, token: int | None):
    parts = array.chunks if isinstance(array, pa.ChunkedArray) else [array]
    for chunk, part in enumerate(parts):
        if row >= len(part):
            row -= len(part)
            continue
        start = part.offsets[row].as_py()
        end = part.offsets[row + 1].as_py()
        if start + j >= end:
            if token is not None or start + j != end:
                raise ValueError("an absent token must be exactly at the end of the shorter sequence")
            return None
        child = part.values
        view = child.slice(start, end - start)
        data = child.buffers()[1]
        index = child.offset + start + j
        if (view.buffers()[1].address != data.address or view.offset + j != index
                or view[j].as_py() != token or struct.unpack_from("<i", data, 4 * index)[0] != token):
            raise ValueError("token witness does not address the original int32 buffer")
        return {
            "chunk": chunk, "parent_index": part.offset + row, "child_offset": part.values.offset,
            "children": [start, end], "index": index, "bytes": [4 * index, 4 * (index + 1)],
        }
    raise ValueError("first mismatched request is missing from Arrow input")


def redact(report: dict) -> dict:
    def strip(note):
        return {k: v for k, v in note.items() if k not in {"id", "expected", "actual"}}

    return {**report, "changes": [strip(d) for d in report["changes"]],
            "first": strip(report["first"]) if report["first"] is not None else None}


def verify(reference_report, native, left, right, limit, summary, trace):
    ref = {**reference_report, "changes": reference_report["changes"][:limit]}
    if summary or not trace:
        ref = redact(ref)
    if trace and ref["first"] is not None:
        note = reference_report["first"]
        ref["addresses"] = {
            "expected": _address(left, note["row"], note["index"], note["expected"]),
            "actual": _address(right, note["candidate_row"], note["index"], note["actual"]),
        }
    if ref != native:
        raise ValueError("PyArrow and Lean disagree on first-token positions, lengths, values or offsets")

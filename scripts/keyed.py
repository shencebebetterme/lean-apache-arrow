#!/usr/bin/env python3
"""Check predictions by unique integer ID across complete IPC / Parquet partitions."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

import pyarrow as pa
import pyarrow.compute as pc

if __package__:
    from . import audit, token_reference
    from .certify import certify, save_certificate
    from .keyed_binding import digest
else:
    import audit
    import token_reference
    from certify import certify, save_certificate
    from keyed_binding import digest

Vector = pa.Array | pa.ChunkedArray


def _source(array: Vector) -> dict:
    data = audit.snapshot(array, [])
    del data["slices"]
    return data


def _positions(ids: list[int]) -> tuple[dict[int, int], dict]:
    # Preserve the first occurrence and detect repeated IDs before any join.
    result = {}
    duplicates = {}
    for row, key in enumerate(ids):
        if key in result:
            duplicates.setdefault(key, row)
        else:
            result[key] = row
    if duplicates:
        key = min(duplicates)
        return {}, {"code": "duplicate_id", "first_row": result[key], "row": duplicates[key]}
    return result, {}


def _reference(
    ids: Vector, values: Vector, other_ids: Vector, other_values: Vector, *, take_indices: bool, tokens: bool
) -> dict:
    """Use a hash join plus PyArrow.take, independently of Lean's sort/merge."""
    left, right = ids.to_pylist(), other_ids.to_pylist()
    for side, keys, column in (("expected", left, values), ("candidate", right, other_values)):
        if len(keys) != len(column):
            return {"invalid": {"code": "column_length", "side": side,
                                "id_length": len(keys), "value_length": len(column)}}
        if None in keys:
            return {"invalid": {"code": "null_id", "side": side, "row": keys.index(None)}}

    sources, problem = _positions(left)
    if problem:
        return {"invalid": {"side": "expected", **problem}}
    targets, problem = _positions(right)
    if problem:
        return {"invalid": {"side": "candidate", **problem}}
    gap = sources.keys() ^ targets.keys()
    if gap:
        key = min(gap)
        if key in sources:
            return {"invalid": {"code": "missing_id", "side": "expected", "row": sources[key]}}
        return {"invalid": {"code": "unexpected_id", "side": "candidate", "row": targets[key]}}

    order = [targets[key] for key in left]
    take = pa.array(order, type=pa.int64())
    if pc.take(other_ids, take).to_pylist() != left:
        raise ValueError("PyArrow.take did not recover the source ID order")
    expected = audit.normalized(audit.decoded(values).to_pylist())
    if tokens:
        problem = token_reference.invalid(expected, other_values.to_pylist())
        if problem:
            return {"invalid": problem}
    actual = audit.normalized(pc.take(audit.decoded(other_values), take).to_pylist())
    rows = [i for i, (a, b) in enumerate(zip(expected, actual, strict=True)) if a != b]
    result = {"rows": rows, "moved_count": sum(i != j for i, j in enumerate(order))}
    if tokens:
        result["tokens"] = token_reference.reference(left, order, expected, actual, rows)
    if take_indices:
        result["take_indices"] = order
    if rows:
        i = rows[0]
        result.update(id=left[i], candidate_row=order[i], expected=expected[i], actual=actual[i])
    return result


def _check_result(ref, lean, status, length, limit, reveal):
    if lean.get("take_indices") != ref.get("take_indices"):
        raise ValueError("PyArrow and Lean disagree on the gather permutation")
    if "invalid" in ref:
        error = lean.get("error", {})
        if (status != 2 or lean.get("ok") is not False or "diff" in lean or "tokens" in lean
                or any(error.get(k) != v for k, v in ref["invalid"].items())):
            raise ValueError("PyArrow and Lean disagree on why the comparison was rejected")
        return

    rows = ref["rows"]
    diff = {"expected_length": length, "actual_length": length,
            "mismatch_count": len(rows), "rows": rows[:limit]}
    if (status != int(bool(rows)) or lean.get("ok") is not (not rows)
            or lean.get("matches") is not (not rows) or lean.get("moved_count") != ref["moved_count"]
            or lean.get("diff") != diff):
        raise ValueError("PyArrow.take and Lean disagree on the aligned rows")
    if not rows:
        return
    if lean["error"]["code"] != "row_mismatch":
        raise ValueError("expected a prediction mismatch")
    _check_first(ref, lean["error"], reveal)


def _check_first(ref, err, reveal):
    if (err["row"] != ref["rows"][0]
            or err["candidate_row"] != ref["candidate_row"]
            or ("id" in err) != reveal or (reveal and err["id"] != ref["id"])):
        raise ValueError("PyArrow and Lean disagree on the first misassigned prediction")
    for side in ("expected", "actual"):
        meta = err[side]
        if (not meta["present"] or meta["null"] != (ref[side] is None)
                or ("value" in meta) != reveal or (reveal and meta["value"] != ref[side])):
            raise ValueError(f"PyArrow and Lean disagree on the {side} prediction")


def snapshot_keyed(expected_ids, expected_values, candidate_ids, candidate_values, *, tokens=False):
    if not all(pa.types.is_integer(c.type) for c in (expected_ids, candidate_ids)):
        raise ValueError("IDs must be integer columns")
    if tokens:
        token_reference.validate_layout(expected_values.type)
        token_reference.validate_layout(candidate_values.type)
    left, right = map(audit.value_type, (expected_values.type, candidate_values.type))
    if left != right and not (pa.types.is_integer(left) and pa.types.is_integer(right)):
        raise ValueError(f"incompatible prediction types {left} and {right}")
    return {
        "expected": {"ids": _source(expected_ids), "values": _source(expected_values)},
        "candidate": {"ids": _source(candidate_ids), "values": _source(candidate_values)},
    }


def check_keyed(
    expected_ids: Vector,
    expected_values: Vector,
    candidate_ids: Vector,
    candidate_values: Vector,
    *,
    diff_limit: int = 10,
    summary: bool = False,
    trace: bool = False,
    take_indices: bool = False,
    tokens: bool = False,
    save: Path | None = None,
    certificate_dir: Path | None = None,
    _files: dict | None = None,
) -> dict:
    """Compare two ID/value tables, with an optional complete Lean/Nanoda proof.

    Invalid keys return a rejection without 'diff' or a certificate. A valid
    comparison can prove either equality or the complete list of changed rows.
    Set take_indices=True to retain the candidate positions in source ID order.
    Set tokens=True to verify the earliest differing token of each request.
    Snapshots and proof files include all original buffers and hidden bytes.
    """
    if diff_limit is None:
        raise ValueError("supply a nonnegative diff_limit")
    audit.validate_limit(diff_limit)
    data = snapshot_keyed(expected_ids, expected_values, candidate_ids, candidate_values, tokens=tokens)
    audit.save_snapshot(data, save)
    # Match the saved snapshot byte-for-byte, even when the proof is requested separately.
    raw = (json.dumps(data, indent=2) + "\n").encode()
    command = [audit.EXE, "--by-id", "--diff-limit", str(diff_limit)]
    if summary:
        command.append("--summary")
    if trace:
        command.append("--trace")
    verify_take = take_indices or (certificate_dir is not None and not tokens)
    if verify_take:
        command.append("--take-indices")
    if tokens:
        command.append("--tokens")
    process = subprocess.run(command, input=raw, capture_output=True, check=False)
    if process.returncode not in (0, 1, 2) or not process.stdout:
        raise RuntimeError(f"arrow-slice failed ({process.returncode}): {process.stderr.decode(errors='replace')}")
    lean = json.loads(process.stdout)
    ref = _reference(expected_ids, expected_values, candidate_ids, candidate_values,
                     take_indices=verify_take, tokens=tokens)
    _check_result(ref, lean, process.returncode, len(expected_ids), diff_limit, trace and not summary and not tokens)
    if not take_indices:
        lean.pop("take_indices", None)
    if "tokens" in ref:
        token_reference.verify(ref["tokens"], lean.get("tokens"), expected_values, candidate_values,
                               diff_limit, summary, trace)
    report = {
        "ok": lean["ok"], "pyarrow": pa.__version__, "input_rows": len(expected_ids),
        "candidate_rows": len(candidate_ids), "lean": lean,
    }
    if certificate_dir is not None and "invalid" not in ref:
        proof, record = certify(raw, by_id=True, tokens=tokens, files=_files)
        if (record["diff"] != {**lean["diff"], "rows": ref["rows"]}
                or record["moved_count"] != ref["moved_count"] or record["matches"] != lean["ok"]):
            raise ValueError("certificate and PyArrow disagree")
        if not tokens and record["take_sha256"] != digest(ref["take_indices"]):
            raise ValueError("certificate and PyArrow disagree on take indices")
        if tokens and record["tokens"] != ref["tokens"]:
            raise ValueError("token certificate and PyArrow disagree")
        save_certificate(Path(certificate_dir), proof, record, snapshot=raw)
        if tokens and (summary or not trace):
            record = {**record, "tokens": token_reference.redact(record["tokens"])}
        report["certificate"] = record
    return report


def _read(path: Path, key: str, value: str, size: int, hashes: list[str] | None):
    if key == value:
        raise ValueError("ID and prediction must name different columns")
    if hashes is None:
        stream = pa.memory_map(str(path), "r")
    else:
        # Both column reads and the digest use this one immutable copy.
        raw = Path(path).read_bytes()
        hashes.append(hashlib.sha256(raw).hexdigest())
        stream = pa.BufferReader(raw)
    with stream as source:
        ids = audit.select(source, key, None, size)
        source.seek(0)
        values = audit.select(source, value, None, size)
    return ids, values


def _concat(columns: tuple[pa.ChunkedArray, ...]) -> pa.ChunkedArray:
    ty = columns[0].type
    if any(c.type != ty for c in columns):
        raise ValueError("candidate partition types must agree within each column")
    return pa.chunked_array([chunk for c in columns for chunk in c.chunks], type=ty)


def read_files(expected, candidates, *, id_column, column, candidate_id=None,
               candidate_column=None, batch_size=128, bind=True):
    """Keep expected and candidate selectors, file contents and partition order together."""
    if not candidates:
        raise ValueError("supply at least one candidate partition")
    if type(batch_size) is not int or not 0 < batch_size < 1 << 63:
        raise ValueError("batch_size must be a positive signed 64-bit integer")
    key = candidate_id if candidate_id is not None else id_column
    value = candidate_column if candidate_column is not None else column
    hashes = [] if bind else None
    source = _read(expected, id_column, column, batch_size, hashes)
    parts = [_read(path, key, value, batch_size, hashes) for path in candidates]
    actual = [_concat(col) for col in zip(*parts, strict=True)]
    files = None if hashes is None else {
        "version": 1, "pyarrow": pa.__version__, "batch_size": batch_size,
        "expected": {"id": id_column, "column": column, "sha256": hashes[0]},
        "candidate": {"id": key, "column": value, "sha256": hashes[1:]},
    }
    return (*source, *actual), files


def check_files(
    expected: Path,
    candidates: list[Path],
    *,
    id_column: str,
    column: str,
    candidate_id: str | None = None,
    candidate_column: str | None = None,
    batch_size: int | None = None,
    diff_limit: int = 10,
    summary: bool = False,
    trace: bool = False,
    take_indices: bool = False,
    tokens: bool = False,
    save: Path | None = None,
    certificate_dir: Path | None = None,
) -> dict:
    """Read all rows. The candidate position refers to the concatenated partitions."""
    if batch_size is None:
        batch_size = 65536 if certificate_dir is None else (16 if tokens else 128)
    vectors, files = read_files(
        expected, candidates, id_column=id_column, column=column, candidate_id=candidate_id,
        candidate_column=candidate_column, batch_size=batch_size,
        bind=certificate_dir is not None and not tokens,
    )
    return check_keyed(*vectors, summary=summary, trace=trace, diff_limit=diff_limit,
                       take_indices=take_indices, tokens=tokens, save=save,
                       certificate_dir=certificate_dir, _files=files)


def _save_take(path: Path, indices: list[int]) -> None:
    """One zero-based candidate row number per expected row, in source order."""
    table = pa.table({"candidate_row": pa.array(indices, type=pa.int64())})
    fd = os.open(path, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
    with os.fdopen(fd, "wb") as out, pa.ipc.new_file(out, table.schema) as writer:
        writer.write_table(table)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, help="expected IPC file/stream, Feather or Parquet")
    parser.add_argument("--id", required=True, help="non-null integer ID column")
    parser.add_argument("--column", required=True, help="prediction or payload column")
    parser.add_argument("--candidate", type=Path, action="append", required=True,
                        help="repeat to concatenate candidate partitions in argument order")
    parser.add_argument("--candidate-id", help="candidate ID column name (defaults to --id)")
    parser.add_argument("--candidate-column", help="candidate prediction column (defaults to --column)")
    parser.add_argument("--batch-size", type=audit.nonnegative,
                        help="Parquet rows per block (65536, or 128 for proofs and 16 for token proofs)")
    parser.add_argument("--diff-limit", type=audit.nonnegative, default=10,
                        help="maximum expected row positions in the native report (default 10)")
    parser.add_argument("--tokens", action="store_true",
                        help="verify first differences of generated List<int32> values, including strict prefixes")
    parser.add_argument("--trace", action="store_true",
                        help="reveal the first ID, values and addresses. Token mode reveals retained witness IDs and tokens, including all certified changes")
    parser.add_argument("--summary", action="store_true", help="omit ID and payload even with --trace")
    parser.add_argument("--save-take", type=Path, metavar="INDICES.arrow",
                        help="write the complete candidate order to a new private Arrow IPC file")
    parser.add_argument("--save", type=Path, help="save ALL raw buffers in a new private snapshot")
    parser.add_argument("--certify", type=Path, help="independently replay and save ALL buffers, proof and changed positions in a new private directory")
    args = parser.parse_args()
    try:
        report = check_files(args.file, args.candidate, id_column=args.id, column=args.column,
                             candidate_id=args.candidate_id, candidate_column=args.candidate_column,
                             batch_size=args.batch_size, summary=args.summary, trace=args.trace,
                             diff_limit=args.diff_limit, save=args.save, certificate_dir=args.certify,
                             take_indices=args.save_take is not None, tokens=args.tokens)
        if args.save_take is not None and "take_indices" in report["lean"]:
            _save_take(args.save_take, report["lean"].pop("take_indices"))
        print(json.dumps(report, separators=(",", ":")))
        if "diff" not in report["lean"]:
            return 2
        return 0 if report["ok"] else 1
    except (OSError, ValueError, LookupError, pa.ArrowException, TypeError, StopIteration, RuntimeError, OverflowError) as exc:
        print(f"keyed: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())

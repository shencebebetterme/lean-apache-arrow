#!/usr/bin/env python3
"""Check batch membership and observed predictions by unique sample ID."""

from __future__ import annotations

import argparse
import json
import subprocess
from collections import Counter
from pathlib import Path

import pyarrow as pa
import pyarrow.compute as pc

if __package__:
    from . import audit, keyed
    from .certify import certify, save_certificate
else:
    import audit
    import keyed
    from certify import certify, save_certificate

Vector = pa.Array | pa.ChunkedArray


def _absent(ids, before, after):
    # Each source batch can split into several target batches. The earliest
    # member sent elsewhere is the first ID in a different target bucket.
    # At most two buckets are inspected per request, including giant batches.
    buckets = {}
    for key, a, b in zip(ids, before, after, strict=True):
        buckets.setdefault(a, {}).setdefault(b, key)
    return [next((i for target, i in buckets[a].items() if target != b), None)
            for a, b in zip(before, after, strict=True)]


def _membership(ids, expected, other, prediction):
    order = prediction["take_indices"]
    left = expected.to_pylist()
    right = pc.take(other, pa.array(order, type=pa.int64())).to_pylist()
    counts, actual = Counter(left), Counter(right)
    lost = _absent(ids, left, right)
    gained = _absent(ids, right, left)
    changes = []
    for i, key in enumerate(ids):
        if lost[i] is None and gained[i] is None:
            continue
        changes.append({
            "row": i, "candidate_row": order[i], "id": key,
            "expected_batch": left[i], "actual_batch": right[i],
            "expected_size": counts[left[i]], "actual_size": actual[right[i]],
            "lost_peer": lost[i] is not None, "gained_peer": gained[i] is not None,
            "missing_id": lost[i], "added_id": gained[i],
        })
    changed = set(prediction["rows"])
    overlap = [d for d in changes if d["row"] in changed]
    return {
        "mismatch_count": len(changes), "rows": [d["row"] for d in changes], "changes": changes,
        "first": changes[0] if changes else None, "overlap_count": len(overlap),
        "overlap_rows": [d["row"] for d in overlap], "first_overlap": overlap[0] if overlap else None,
    }


def _display(full: dict, limit: int, reveal: bool):
    def render(d):
        if d is None or reveal:
            return d
        return {k: v for k, v in d.items() if k not in {
            "id", "expected_batch", "actual_batch", "missing_id", "added_id",
        }}

    return {**full, "changes": [render(d) for d in full["changes"][:limit]],
            "rows": full["rows"][:limit], "overlap_rows": full["overlap_rows"][:limit],
            "first": render(full["first"]), "first_overlap": render(full["first_overlap"])}


def _invalid_batch(side, batches, n):
    if len(batches) != n:
        return {"code": "batch_length", "side": side, "batch_length": len(batches), "id_length": n}
    if batches.null_count:
        return {"code": "null_batch_id", "side": side, "row": batches.to_pylist().index(None)}
    return None


def _verify(lean, status, prediction, members, size, limit, reveal):
    rows = prediction["rows"]
    passed = not rows and not members["changes"]
    diff = {"expected_length": size, "actual_length": size, "mismatch_count": len(rows), "rows": rows[:limit]}
    if (status != int(not passed) or lean["ok"] != passed or lean["matches"] != passed
            or lean["predictions_match"] != (not rows) or lean["batches_match"] != (not members["changes"])
            or lean["diff"] != diff or lean["moved_count"] != prediction["moved_count"]
            or lean["take_indices"] != prediction["take_indices"]
            or lean["batches"] != _display(members, limit, reveal)):
        raise ValueError("PyArrow and Lean disagree on output alignment, batch membership or witnesses")
    if not passed:
        expected = "batch_mismatch" if members["changes"] else "row_mismatch"
        if lean["error"]["code"] != expected:
            raise ValueError("incorrect batch rejection")
    if rows:
        keyed._check_first(prediction, lean["first_prediction"], reveal)
    elif "first_prediction" in lean:
        raise ValueError("unexpected output mismatch")


def check_batches(
    expected_ids: Vector, expected_batches: Vector, expected_values: Vector,
    candidate_ids: Vector, candidate_batches: Vector, candidate_values: Vector, *,
    diff_limit: int = 10, trace: bool = False, summary: bool = False, take_indices: bool = False,
    save: Path | None = None, certificate_dir: Path | None = None,
) -> dict:
    """Compare sets of co-batched sample IDs independently of output equality.

    Batch IDs must identify complete inference calls within each run. They
    may be renamed across runs. Use immutable inputs and private proof paths.
    """
    if diff_limit is None:
        raise ValueError("supply a nonnegative diff_limit")
    audit.validate_limit(diff_limit)
    if not all(pa.types.is_integer(c.type) for c in
               (expected_ids, expected_batches, candidate_ids, candidate_batches)):
        raise ValueError("sample and batch IDs must be integer columns")
    left, right = map(audit.value_type, (expected_values.type, candidate_values.type))
    if left != right and not (pa.types.is_integer(left) and pa.types.is_integer(right)):
        raise ValueError(f"incompatible prediction types {left} and {right}")

    def source(ids, batches, values):
        return {"ids": keyed._source(ids), "batch_ids": keyed._source(batches), "values": keyed._source(values)}

    case = {"expected": source(expected_ids, expected_batches, expected_values),
            "candidate": source(candidate_ids, candidate_batches, candidate_values)}
    audit.save_snapshot(case, save)
    raw = (json.dumps(case, indent=2) + "\n").encode()
    cmd = [audit.EXE, "--by-id", "--batches", "--take-indices", "--diff-limit", str(diff_limit)]
    if trace:
        cmd.append("--trace")
    if summary:
        cmd.append("--summary")
    proc = subprocess.run(cmd, input=raw, capture_output=True, check=False)
    if proc.returncode not in (0, 1, 2) or not proc.stdout:
        raise RuntimeError(f"arrow-slice failed ({proc.returncode}): {proc.stderr.decode(errors='replace')}")
    lean = json.loads(proc.stdout)
    report = {"ok": lean["ok"], "input_rows": len(expected_ids), "candidate_rows": len(candidate_ids),
              "pyarrow": pa.__version__, "lean": lean}
    prediction = keyed._reference(expected_ids, expected_values, candidate_ids, candidate_values,
                                  take_indices=True, tokens=False)
    problem = (prediction.get("invalid") or _invalid_batch("expected", expected_batches, len(expected_ids))
               or _invalid_batch("candidate", candidate_batches, len(candidate_ids)))
    if problem:
        keyed._check_result({"invalid": problem}, lean, proc.returncode, len(expected_ids), diff_limit, False)
        if "batches" in lean:
            raise ValueError("invalid input yielded a partial membership comparison")
        return report

    members = _membership(expected_ids.to_pylist(), expected_batches, candidate_batches, prediction)
    reveal = trace and not summary
    _verify(lean, proc.returncode, prediction, members, len(expected_ids), diff_limit, reveal)
    if not take_indices:
        del lean["take_indices"]
    if certificate_dir is not None:
        proof, record = certify(raw, batches=True)
        if (record["matches"] != report["ok"] or record["moved_count"] != prediction["moved_count"]
                or record["diff"] != {**lean["diff"], "rows": prediction["rows"]} or record["batches"] != members):
            raise ValueError("batch certificate and PyArrow disagree")
        save_certificate(Path(certificate_dir), proof, record, snapshot=raw)
        if not reveal:
            record = {**record, "batches": _display(members, len(expected_ids), False)}
        report["certificate"] = record
    return report


def _read(path, columns, size):
    if len(set(columns)) != len(columns):
        raise ValueError("sample ID, batch ID and output must name distinct columns")
    with pa.memory_map(str(path), "r") as source:
        result = []
        for name in columns:
            source.seek(0)
            result.append(audit.select(source, name, None, size))
        return result


def check_files(
    expected: Path, candidates: list[Path], *, id_column: str, batch_column: str, column: str,
    candidate_id: str | None = None, candidate_batch: str | None = None, candidate_column: str | None = None,
    batch_size: int | None = None, diff_limit: int = 10, trace: bool = False, summary: bool = False,
    take_indices: bool = False, save: Path | None = None, certificate_dir: Path | None = None,
) -> dict:
    """Parquet read size is independent of the execution batch ID column."""
    if not candidates:
        raise ValueError("supply at least one candidate partition")
    if batch_size is None:
        batch_size = 128 if certificate_dir is not None else 65536
    if type(batch_size) is not int or not 0 < batch_size < 1 << 63:
        raise ValueError("batch_size must be a positive signed 64-bit integer")
    names = (id_column, batch_column, column)
    others = tuple(a if a is not None else b for a, b in
                   zip((candidate_id, candidate_batch, candidate_column), names, strict=True))
    left = _read(expected, names, batch_size)
    parts = [_read(path, others, batch_size) for path in candidates]
    right = [keyed._concat(col) for col in zip(*parts, strict=True)]
    return check_batches(*left, *right, diff_limit=diff_limit, trace=trace, summary=summary,
                         take_indices=take_indices, save=save, certificate_dir=certificate_dir)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, help="reference IPC file/stream, Feather or Parquet")
    parser.add_argument("--id", required=True, help="unique integer sample ID column")
    parser.add_argument("--batch-id", required=True, help="integer inference batch ID, unique per call within a run")
    parser.add_argument("--column", required=True, help="prediction column")
    parser.add_argument("--candidate", required=True, type=Path, action="append", help="repeat for worker partitions")
    parser.add_argument("--candidate-id", help="candidate sample ID column")
    parser.add_argument("--candidate-batch-id", help="candidate execution batch ID column")
    parser.add_argument("--candidate-column", help="candidate prediction column")
    parser.add_argument("--batch-size", type=audit.nonnegative, help="Parquet read size, independent of inference")
    parser.add_argument("--diff-limit", type=audit.nonnegative, default=10, help="retain up to N positions per diff")
    parser.add_argument("--trace", action="store_true", help="show IDs, peer witnesses and first prediction mismatch")
    parser.add_argument("--summary", action="store_true", help="hide ID and prediction values in CLI output")
    parser.add_argument("--save-take", type=Path, help="export candidate positions in expected ID order as Arrow IPC")
    parser.add_argument("--save", type=Path, help="save ALL buffers in a new private snapshot")
    parser.add_argument("--certify", type=Path, help="check and save a complete private Lean and Nanoda certificate")
    args = parser.parse_args()
    try:
        result = check_files(
            args.file, args.candidate, id_column=args.id, batch_column=args.batch_id, column=args.column,
            candidate_id=args.candidate_id, candidate_batch=args.candidate_batch_id,
            candidate_column=args.candidate_column, batch_size=args.batch_size, diff_limit=args.diff_limit,
            trace=args.trace, summary=args.summary, take_indices=args.save_take is not None,
            save=args.save, certificate_dir=args.certify,
        )
        if args.save_take is not None and "take_indices" in result["lean"]:
            keyed._save_take(args.save_take, result["lean"].pop("take_indices"))
        print(json.dumps(result, separators=(",", ":")))
        if "diff" not in result["lean"]:
            return 2
        return int(not result["ok"])
    except (OSError, ValueError, LookupError, pa.ArrowException, TypeError, StopIteration, RuntimeError, OverflowError) as exc:
        parser.exit(2, f"batches: {exc}\n")


if __name__ == "__main__":
    raise SystemExit(main())

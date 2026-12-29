#!/usr/bin/env python3
"""Check a bounded nested Arrow writeback. Only generated Lean is ever compiled."""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DAY = 86_400_000_000
MAX_RECORD = 256 * 1024
MAX_BUFFER_BYTES = 12 * 1024
MAX_CHUNKS = 24
MAX_ROWS = 64
MAX_CHILDREN = 256


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique(pairs):
    result = {}
    for k, v in pairs:
        require(k not in result, "duplicate JSON key")
        result[k] = v
    return result


def unsupported(_):
    raise ValueError("only exact integers are supported")


def fields(obj, names):
    require(type(obj) is dict and obj.keys() == set(names.split()), f"expected fields {names}")


def nat(n, limit):
    require(type(n) is int and 0 <= n <= limit, f"expected integer in [0, {limit}]")
    return n


def array(xs, bound):
    require(type(xs) is list and len(xs) <= bound, f"expected array of length at most {bound}")
    return xs


def bit(buf, i):
    return buf is None or bool(buf[i // 8] & (1 << (i % 8)))


def vector(xs, emit=str):
    return "[" + ", ".join(emit(x) for x in xs) + "]"


def record(*parts):
    return "⟨" + ", ".join(map(str, parts)) + "⟩"


def literal(buf):
    return record(record(vector(buf)))


def bitmap(buf):
    return "none" if buf is None else "some " + literal(buf)


def tag(row):
    return record(*row) if len(row) == 3 else record(record(*row[:3]), row[3])


def optional(value, emit=str):
    return "none" if value is None else "some " + emit(value)


class Reader:
    """Python decoder for diagnostics and a fixed grammar of typed Lean numerals."""

    def __init__(self):
        self.remaining = MAX_BUFFER_BYTES

    def buf(self, text, needed, *, valid=False):
        if valid and text is None:
            return None
        require(type(text) is str and re.fullmatch(r"(?:[0-9a-f]{2})*", text), "expected lowercase hex bytes")
        raw = bytes.fromhex(text)
        require(len(raw) >= needed, "short physical buffer")
        self.remaining -= len(raw)
        require(self.remaining >= 0, "buffer budget exceeded")
        return raw

    def view(self, c):
        start = nat(c["offset"], MAX_CHILDREN)
        size = nat(c["length"], MAX_CHILDREN)
        end = nat(start + size, MAX_CHILDREN)
        valid = self.buf(c["valid"], (end + 7) // 8, valid=True)
        return start, end, valid, record(start, size)

    def structs(self, c):
        fields(c, "offset length valid fieldOffset fieldValid data")
        start, end, valid, view = self.view(c)
        offset = nat(c["fieldOffset"], MAX_CHILDREN)
        require(offset >= start, "field offset precedes struct offset")
        stop = nat(offset + end - start, MAX_CHILDREN)
        child = self.buf(c["fieldValid"], (stop + 7) // 8, valid=True)
        data = self.buf(c["data"], 2 * stop)
        values = []
        for i in range(start, end):
            j = offset + i - start
            word = int.from_bytes(data[2 * j : 2 * j + 2], "little", signed=True)
            # None = null struct. (None,) = present struct with a null v.
            values.append((word if bit(child, j) else None,) if bit(valid, i) else None)
        return values, record(view, bitmap(valid), offset, bitmap(child), literal(data))

    def lists(self, c):
        fields(c, "offset length valid offsets child")
        start, end, valid, view = self.view(c)
        data = self.buf(c["offsets"], (end + 1) * 4)
        children, sub = self.structs(c["child"])
        offsets = [
            int.from_bytes(data[4 * i : 4 * i + 4], "little", signed=True) for i in range(start, end + 1)
        ]
        require(
            0 <= offsets[0] and offsets[-1] <= len(children) and offsets == sorted(offsets),
            "invalid list offsets, including under null",
        )
        values = [
            children[a:b] if bit(valid, start + i) else None
            for i, (a, b) in enumerate(itertools.pairwise(offsets))
        ]
        return values, record(view, bitmap(valid), literal(data), sub)

    def mask(self, c):
        fields(c, "offset length valid bits")
        start, end, valid, view = self.view(c)
        bits = self.buf(c["bits"], (end + 7) // 8)
        values = [bit(bits, i) if bit(valid, i) else None for i in range(start, end)]
        return values, record(view, bitmap(valid), literal(bits))

    def chunks(self, chunks, decode, bound):
        decoded = [decode(c) for c in array(chunks, MAX_CHUNKS)]
        values = [x for xs, _ in decoded for x in xs]
        require(len(values) <= bound, "too many decoded slots")
        if decode == self.lists:
            require(sum(len(row or []) for row in values) <= MAX_CHILDREN, "too many visible children")
        return values, vector(code for _, code in decoded)


def read_tags(tags, size, width):
    require(type(tags) is list and len(tags) == size, "tag count must equal physical row count")
    for row in tags:
        require(type(row) is list and len(row) == width, "wrong tag width")
        for n in row:
            nat(n, 2**32 - 1)
    return vector(tags, tag)


def errors(expected, actual):
    overlap = min(len(expected), len(actual))
    return [i for i in range(overlap) if expected[i] != actual[i]] + list(
        range(overlap, max(len(expected), len(actual)))
    )


def at(xs, i):
    return xs[i] if i < len(xs) else None


def generate(raw):
    """Every JSON value is validated before interpolation. No input supplies Lean syntax."""
    require(len(raw) <= MAX_RECORD, "record exceeds 256 KiB")
    doc = json.loads(
        raw.decode("utf-8"), object_pairs_hook=unique, parse_float=unsupported, parse_constant=unsupported
    )
    fields(doc, "format source groups query lists mask filtered selected flat owners")
    require(doc["format"] == "arrow-nested-v1", "unrecognized record version")
    fields(doc["source"], "sha256 pyarrow")
    digest = doc["source"]["sha256"]
    require(type(digest) is str and re.fullmatch(r"[0-9a-f]{64}", digest), "expected SHA-256")
    require(doc["source"]["pyarrow"] == "27.0.0", "unsupported PyArrow version")
    fields(doc["query"], "beforeUs atUs")
    before = nat(doc["query"]["beforeUs"], 2**63 - 1)
    target = nat(doc["query"]["atUs"], DAY - 1)
    groups = array(doc["groups"], MAX_CHUNKS)
    require(groups, "missing row groups")
    ids, flags = [], []
    for g, xs in enumerate(groups):
        for j, ts in enumerate(array(xs, MAX_ROWS)):
            ids.append([len(ids), g, j])
            if ts is not None:
                nat(ts, 2**63 - 1)
            flags.append(None if ts is None else ts < before and ts % DAY == target)
    require(len(ids) <= MAX_ROWS, "too many source rows")

    reader = Reader()
    source, chunks = reader.chunks(doc["lists"], reader.lists, MAX_ROWS)
    observed, masks = reader.chunks(doc["mask"], reader.mask, MAX_ROWS)
    kept, filtered = reader.chunks(doc["filtered"], reader.lists, MAX_ROWS)
    output, flat = reader.chunks(doc["flat"], reader.structs, MAX_CHILDREN)
    require(len(ids) == len(source), "row groups do not cover the source")
    selected = read_tags(doc["selected"], len(kept), 3)
    owners = read_tags(doc["owners"], len(output), 4)

    keep = [(a, row) for a, row, flag in zip(ids, source, flags, strict=True) if flag]
    expected = [(a + [i], child) for a, row in keep for i, child in enumerate(row or [])]
    expected_owners = [a for a, _ in expected]
    # Field order matches Arrow.Nested.Observation. The kernel evaluates the
    # independent logical reference and checks every count and mismatch list.
    metrics = {
        "groups": len(groups),
        "rows": len(ids),
        "chunks": len(doc["lists"]),
        "maskChunks": len(doc["mask"]),
        "nullFlags": observed.count(None),
        "selected": [a[0] for a in doc["selected"]],
        "nullLists": kept.count(None),
        "emptyLists": kept.count([]),
        "children": len(output),
        "nullStructs": output.count(None),
        "nullFields": output.count((None,)),
        "parents": [a[0] for a in doc["owners"]],
        "maskErrors": errors(flags, observed),
        "selectedErrors": errors([a for a, _ in keep], doc["selected"]),
        "nestedErrors": errors([row for _, row in keep], kept),
        "ownerErrors": errors(expected_owners, doc["owners"]),
        "payloadErrors": errors([child for _, child in expected], output),
    }
    stages = (
        ("maskErrors", "filter_mask"),
        ("selectedErrors", "filtered_identity"),
        ("nestedErrors", "filtered_payload"),
        ("ownerErrors", "child_owner"),
        ("payloadErrors", "child_payload"),
    )
    fault = next((reason for key, reason in stages if metrics[key]), None)
    detail = ""
    first = None
    if metrics["ownerErrors"]:
        i = metrics["ownerErrors"][0]
        exp, got = at(expected_owners, i), at(doc["owners"], i)
        first = {"index": i, "expected": exp, "actual": got}
        detail = f"""
theorem firstOwner :
    sample.report.ownerErrors.head? = some {i} ∧
    ((sample.expected.flatMap Arrow.Nested.expand).map Prod.fst)[{i}]? = {optional(exp, tag)} ∧
    sample.owners[{i}]? = {optional(got, tag)} := by decide +kernel
"""

    data = record(
        vector(groups, lambda xs: vector(xs, optional)),
        record(before, target),
        chunks,
        masks,
        filtered,
        selected,
        flat,
        owners,
    )
    proof = f"""import Arrow.NestedReport

namespace NestedReplay
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000

def inputSHA256 : String := "{hashlib.sha256(raw).hexdigest()}"
def parquetSHA256 : String := "{digest}"

def sample : Arrow.Nested.Trace := {data}

theorem layout : sample.validate = true := by decide +kernel

theorem observation : sample.report = {record(*metrics.values())} := by decide +kernel
{detail}"""
    if fault is None:
        proof += """
theorem checked : sample.check = true := by
  rw [Arrow.Nested.Trace.check_replay]
  decide +kernel
theorem result : Arrow.Nested.Writeback sample := Arrow.Nested.sound checked
theorem unique : sample.owners.Nodup := result.once
"""
    else:
        proof += """
theorem rejected : sample.check = false := by
  rw [Arrow.Nested.Trace.check_replay]
  decide +kernel
theorem result : ¬Arrow.Nested.Writeback sample := Arrow.Nested.refused rejected
"""
    proof += "\nend NestedReplay\n"
    return proof.encode(), dict(accepted=fault is None, error=fault, firstOwner=first, **metrics)


def verify(raw, supplied=None):
    try:
        proof, metrics = generate(raw)
    except (ValueError, TypeError, RecursionError) as exc:
        if supplied is not None:
            raise ValueError(f"certificate mismatch: invalid input ({exc})") from exc
        raise
    if supplied is not None and proof != supplied:
        raise ValueError("certificate mismatch")
    # The proof directory never enters the module search path, even for a
    # matching proof. The only source sent to Lean is regenerated in memory.
    run = subprocess.run(
        ["lake", "env", "lean", "--trust=0", "-DwarningAsError=true", "-j1", "-s64000", "--stdin"],
        cwd=ROOT,
        input=proof,
        capture_output=True,
        timeout=120,
        check=False,
    )
    if run.returncode or run.stdout.strip() or run.stderr.strip():
        log = (run.stdout + run.stderr).decode(errors="replace")[:1600]
        raise ValueError(f"Lean replay failed: {log}")
    return proof, metrics


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("record", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", type=Path, help="issue a new certificate, including for a refusal")
    mode.add_argument("--verify", type=Path, help="compare bytes before replaying regenerated source")
    args = parser.parse_args()
    try:
        with args.record.open("rb") as src:
            raw = src.read(MAX_RECORD + 1)
        supplied = None
        if args.verify:
            with args.verify.open("rb") as src:
                supplied = src.read(2 * 1024 * 1024 + 1)
        proof, report = verify(raw, supplied)
        if args.write:
            fd = os.open(args.write, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
            with os.fdopen(fd, "wb") as out:
                out.write(proof)
    except (ValueError, TypeError, OSError, RecursionError, subprocess.TimeoutExpired) as exc:
        print(json.dumps({"verified": False, "error": str(exc)}), file=sys.stderr)
        return 2
    print(json.dumps(dict(verified=True, **report)))
    return 0 if report["accepted"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

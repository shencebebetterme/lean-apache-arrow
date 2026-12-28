#!/usr/bin/env python3
"""Differential tests against native PyArrow, using buffer snapshots over JSONL."""

from __future__ import annotations

import itertools
import json
import random
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

import pyarrow as pa
import pyarrow.parquet as pq
from pyarrow import feather

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import audit
import make_demo

SEED = 20261228


def masked_binary(large=False):
    """Null with a non-empty span, a valid empty slot, padding and a nonzero first offset."""
    fmt = "q" if large else "i"
    offsets = [2, 3, 3, 6, 7, 9, 11, 11, 12, 15, 15, 16, 18, 18, 18, 18, 18]
    return pa.Array.from_buffers(
        pa.large_binary() if large else pa.binary(),
        16,
        [
            pa.py_buffer(b"\xfb\xfe"),
            pa.py_buffer(struct.pack("<17" + fmt, *offsets)),
            pa.py_buffer(b"**a???bcdEFg###hij_padding"),
        ],
    )


def masked_list(large=False):
    child = masked_binary(not large).slice(1, 14)
    ty = pa.large_list(child.type) if large else pa.list_(child.type)
    fmt = "q" if large else "i"
    return pa.Array.from_buffers(
        ty,
        16,
        [
            pa.py_buffer(b"\xf3\xd7"),
            pa.py_buffer(struct.pack("<17" + fmt, 0, 2, 2, 3, 3, 4, 5, 6, 7, 8, 9, 12, 13, 13, 13, 14, 14)),
        ],
        children=[child],
    )


def data_types():
    return [
        pa.int8(),
        pa.int16(),
        pa.int32(),
        pa.int64(),
        pa.uint8(),
        pa.uint16(),
        pa.uint32(),
        pa.uint64(),
        pa.bool_(),
        pa.binary(),
        pa.large_binary(),
        pa.string(),
        pa.large_string(),
        pa.list_(pa.binary()),
        pa.large_list(pa.string()),
        pa.list_(pa.bool_()),
        pa.list_(pa.large_list(pa.uint64())),
        pa.large_list(pa.list_(pa.large_binary())),
    ]


def value(rng: random.Random, ty: pa.DataType, nullable=True):
    if nullable and rng.randrange(4) == 0:
        return None
    if pa.types.is_boolean(ty):
        return bool(rng.getrandbits(1))
    if pa.types.is_integer(ty):
        signed = pa.types.is_signed_integer(ty)
        bound = 1 << (ty.bit_width - int(signed))
        low = -bound if signed else 0
        return rng.choice([low, 0, 1, bound - 1, rng.randrange(low, bound)])
    if pa.types.is_binary(ty) or pa.types.is_large_binary(ty):
        return rng.randbytes(rng.randrange(7))
    if pa.types.is_string(ty) or pa.types.is_large_string(ty):
        return rng.choice(["", "a\0b", "π", "北京", "🏹", "e\u0301", " "])
    return [value(rng, ty.value_type, nullable) for _ in range(rng.randrange(4))]


def corpus():
    # Every pair of start and count in [0,17], including one past the end.
    for large in (False, True):
        for base in (masked_binary(large), masked_list(large)):
            for start, count in itertools.product(range(18), repeat=2):
                yield base, [(start, count)]
    rng = random.Random(SEED)
    for ty in data_types():
        for length in [0, 1, 7, 8, 9, 16, 33, 63]:
            for nullable in (False, True):
                # PyArrow exposes the original buffers, including the discarded prefix.
                prefix = rng.randrange(10) if length else 0
                values = [value(rng, ty, nullable) for _ in range(length + prefix)]
                array = pa.array(values, type=ty).slice(prefix)
                yield array, []
                yield array, [(0, length)]
                yield array, [(length + 1, length + 1)]
                for depth in (1, 2, 3, 5):
                    steps = [(rng.randrange(length + 3), rng.randrange(length + 4)) for _ in range(depth)]
                    yield array, steps


def chunked_corpus():
    for large in (False, True):
        for array in (masked_binary(large), masked_list(large)):
            pieces = [array.slice(i, n) for i, n in [(0, 1), (1, 0), (1, 7), (8, 2), (10, 6)]]
            chunks = pa.chunked_array(pieces)
            for start, count in itertools.product(range(18), repeat=2):
                yield chunks, [(start, count)]
    rng = random.Random(SEED + 1)
    for ty in data_types():
        yield pa.chunked_array([], type=ty), [(0, 0)]
        for n in (0, 1, 7, 8, 16, 31):
            # Independent buffers, including a chunk with zero length.
            chunks = pa.chunked_array(
                [
                    pa.array([value(rng, ty) for _ in range(size + i)], type=ty).slice(i)
                    for i, size in enumerate((n, 0, n + 1, 1, max(0, n - 1)))
                ]
            )
            yield chunks, []
            yield chunks, [(n, n + 2)]
            yield chunks, [(max(0, n - 1), n * 2 + 1), (1, n + 1)]
            yield chunks, [(n, len(chunks)), (len(chunks), 1), (7, 99)]


def differential(*, chunked=False):
    count = 0
    rows = 0
    comparisons = 0
    types = set()
    generator = iter(chunked_corpus() if chunked else corpus())
    while items := list(itertools.islice(generator, 128)):
        source = []
        references = []
        for array, steps in items:
            types.add(str(array.type))
            source.append(json.dumps(audit.snapshot(array, steps)))
            if chunked:
                reference = audit.expected_chunks(array, steps, trace=True)
            else:
                reference = audit.expected(audit.sliced(array, steps), trace=True)
            comparisons += len(steps)
            logical = array.to_pylist()
            for start, n in steps:
                logical = logical[start : start + n]
            if audit.normalized(logical) != reference["values"]:
                raise AssertionError("native PyArrow slice disagrees with Python list slicing")
            references.append(reference)
            rows += reference["length"]
        process = subprocess.run(
            [audit.EXE, "--jsonl", "--trace"],
            text=True,
            capture_output=True,
            timeout=90,
            input="\n".join(source) + "\n",
            check=True,
        )
        responses = process.stdout.splitlines()
        if len(responses) != len(references):
            raise AssertionError("missing JSONL response")
        for reference, response, src in zip(references, responses, source):
            try:
                audit.compare(reference, json.loads(response))
            except ValueError as exc:
                raise AssertionError(f"case {count} failed: {src}\n{reference}\n{response}") from exc
            count += 1
    kind = "ChunkedArray" if chunked else "Array"
    print(
        f"PyArrow {pa.__version__} {kind} | seed {SEED + int(chunked)} | {len(types)} types | "
        f"{count} cases | {rows} output rows | {comparisons} native buffer identity checks"
    )


def candidate_tests():
    """Correct rechunked results, one mutation at every position, all truncations and an extra null."""
    rng = random.Random(SEED + 2)
    arrays = [pa.array([value(rng, ty) for _ in range(16)], type=ty) for ty in data_types()]
    arrays += [masked_binary(), masked_binary(True), masked_list(), masked_list(True)]
    count = 0
    steps = [(1, 14), (1, 12)]
    for array in arrays:
        source = pa.chunked_array([array.slice(0, 5), array.slice(5, 0), array.slice(5, 11)])
        spec = audit.snapshot(source, steps)
        rows = source.slice(1, 14).slice(1, 12).to_pylist()
        variants = [(None, rows), (len(rows), rows + [None])]
        for i, old in enumerate(rows):
            new = None if old is not None else value(rng, array.type, nullable=False)
            variants.extend([(i, rows[:i]), (i, rows[:i] + [new] + rows[i + 1 :])])
        cases = []
        for idx, other in variants:
            candidate = pa.array(other, type=array.type)
            chunks = pa.chunked_array([candidate.slice(0, 4), candidate.slice(4)])
            if chunks.equals(source.slice(2, 12)) != (idx is None):
                raise AssertionError("invalid candidate corpus")
            cases.append(
                json.dumps({**spec, "candidate": {"chunks": audit.snapshot(chunks, [])["chunks"]}})
            )
        proc = subprocess.run(
            [audit.EXE, "--jsonl", "--trace"],
            text=True,
            capture_output=True,
            timeout=60,
            input="\n".join(cases) + "\n",
            check=True,
        )
        responses = proc.stdout.splitlines()
        if len(responses) != len(variants):
            raise AssertionError("missing comparison response")
        for (idx, other), response in zip(variants, responses):
            result = json.loads(response)
            if idx is None:
                audit.compare(
                    {"ok": True, "matches": True, "length": len(rows), "null_count": rows.count(None)},
                    result,
                )
            else:
                error = result["error"]
                if error["code"] != "row_mismatch" or error["row"] != idx:
                    raise AssertionError(f"unexpected mismatch report {response}")
                for field, values in (("expected", rows), ("actual", other)):
                    entry = error[field]
                    if entry["present"] != (idx < len(values)):
                        raise AssertionError(f"missing row misreported {response}")
                    if idx < len(values) and entry["value"] != audit.normalized(values[idx]):
                        raise AssertionError(f"wrong witness value {response}")
            count += 1
    print(f"{count} comparisons of rechunked, mutated, truncated and extended outputs")


def full_diff_tests():
    """Use PyArrow scalar equality as an independent oracle for every aligned position."""
    rng = random.Random(SEED + 3)

    def repartition(array):
        # Split without copying. Repeated cuts insert empty chunks anywhere.
        cuts = sorted([0, len(array)] + [rng.randrange(len(array) + 1) for _ in range(7)])
        cuts.insert(4, cuts[4])
        return pa.chunked_array([array.slice(i, j - i) for i, j in zip(cuts, cuts[1:])])

    arrays = [pa.array([value(rng, ty) for _ in range(33)], type=ty) for ty in data_types()]
    arrays += [masked_binary(), masked_binary(True), masked_list(), masked_list(True)]
    count = 0
    for array in arrays:
        expected = array.slice(1, 30).slice(1, 24)
        rows = expected.to_pylist()
        shuffled = rows.copy()
        rng.shuffle(shuffled)
        variants = [rows, rows[::-1], shuffled, rows[:5], rows + [None, None], [None] * len(rows)]
        for j, (values, limit) in enumerate(zip(variants, [0, 1, 4, 0, 5, 99], strict=True)):
            # Rebuild the candidate with a deliberately nonzero physical offset.
            observed = pa.array([None] + values, type=array.type).slice(1)
            source = array if j == 1 else repartition(array)
            candidate = observed if j == 2 else repartition(observed)
            rows_changed = [
                i for i in range(max(len(expected), len(observed)))
                if i >= len(expected) or i >= len(observed) or not expected[i].equals(observed[i])
            ]
            report = audit.check_candidate(
                source, [(1, 30), (1, 24)], candidate, summary=j % 2 == 0, trace=True, diff_limit=limit
            )
            diff = report["lean"]["diff"]
            if report["ok"] != (not rows_changed) or diff != {
                "expected_length": len(expected), "actual_length": len(observed),
                "mismatch_count": len(rows_changed), "rows": rows_changed[:limit],
            }:
                raise AssertionError(f"scalar equality disagrees with {diff} for {array.type}")
            if rows_changed and report["lean"]["error"]["row"] != rows_changed[0]:
                raise AssertionError("wrong first mismatch")
            count += 1
    empty = pa.chunked_array([], type=pa.int8())
    for limit in (-1, True, 1.5, 2**63):
        try:
            audit.check_candidate(empty, [], empty, diff_limit=limit)
        except ValueError as err:
            if "diff_limit" not in str(err):
                raise
        else:
            raise AssertionError(f"accepted invalid API diff_limit={limit!r}")
    print(f"{count} exact diff reports checked against native PyArrow scalar equality")


def parquet_diff_test():
    """Independently chunked source and prediction output, including a renamed column."""
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        source, target = root / "expected.arrow", root / "actual.parquet"
        values = [i % 10 for i in range(4097)]
        raw = pa.table({"label": pa.array([None] * 7 + values + [None], type=pa.int8())})
        with pa.ipc.new_file(str(source), raw.schema) as writer:
            writer.write_table(raw, max_chunksize=113)
        common = [
            sys.executable, audit.ROOT / "scripts" / "audit.py", source, "--column", "label",
            "--all-batches", "--slice", f"7:{len(values)}", "--batch-size", "53", "--summary", "--trace",
        ]
        for extra in (["--diff-limit", "0"], ["--candidate", target, "--diff-limit", "-1"]):
            proc = subprocess.run(common + extra, capture_output=True, timeout=30)
            if proc.returncode != 2:
                raise AssertionError("invalid diff invocation accepted")
        for name, changed in (("match", []), ("drift", list(range(111, len(values), 71)))):
            other = values.copy()
            for i in changed:
                other[i] = (values[i] + 1) % 10
            pq.write_table(pa.table({"pred": pa.array(other, type=pa.int8())}), target, row_group_size=97)
            snap = root / (name + ".json")
            proc = subprocess.run(
                common + ["--candidate", target, "--candidate-column", "pred", "--diff-limit", "3",
                          "--save", snap], text=True, capture_output=True, timeout=30,
            )
            report = json.loads(proc.stdout)["lean"]
            expected = {"expected_length": len(values), "actual_length": len(other),
                        "mismatch_count": len(changed), "rows": changed[:3]}
            if proc.returncode != int(bool(changed)) or report["diff"] != expected:
                raise AssertionError(f"incorrect Parquet comparison {report}")
            replay = audit.run(json.loads(snap.read_text()), summary=True, trace=True, diff_limit=0)
            if replay.pop("diff") != {**expected, "rows": []}:
                raise AssertionError("changing the report limit changed the count")
            del report["diff"]
            if replay != report:
                raise AssertionError("changing the report limit changed the first witness")
        print("4,097-row IPC-to-Parquet comparison, bounded report and count-only replay passed")


def file_tests():
    data = make_demo.batch()
    table = pa.Table.from_batches([data, data])
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        with pa.ipc.new_file(str(root / "test.arrow"), table.schema) as writer:
            writer.write_table(table)
        with pa.ipc.new_stream(str(root / "test.stream"), table.schema) as writer:
            writer.write_table(table)
        feather.write_feather(table, root / "test.feather", chunksize=11)
        pq.write_table(table, root / "test.parquet", row_group_size=11)
        count = 0
        for path in sorted(root.iterdir()):
            for batch in (0, 1):
                for name in table.column_names:
                    with pa.memory_map(str(path), "r") as src:
                        array = audit.select(src, name, batch, 11)
                        if not array.equals(data.column(name)):
                            raise AssertionError(f"misread {path.suffix} batch {batch} column {name}")
                        audit.check_array(array, [(5, 6), (2, 3)], summary=batch == 1, trace=True)
                        count += 1
            for name in table.column_names:
                with pa.memory_map(str(path), "r") as src:
                    chunks = audit.select(src, name, None, 11)
                    if not chunks.equals(table[name]):
                        raise AssertionError(f"misread {path.suffix} chunks in column {name}")
                    audit.check_array(chunks, [(7, 9), (1, 5)], trace=True)
                    count += 1
        print(f"{count} IPC file / stream / Feather v2 / Parquet batch and column checks")
        snap = root / "saved.json"
        args = [
            sys.executable,
            audit.ROOT / "scripts" / "audit.py",
            root / "test.arrow",
            "--column",
            "event",
            "--slice",
            "6:5",
            "--slice",
            "1:3",
            "--save",
            snap,
        ]
        proc = subprocess.run(args, check=True, text=True, capture_output=True, timeout=30)
        if json.loads(proc.stdout)["lean"]["values"] != ["41", None, ""]:
            raise AssertionError("unexpected file audit result")
        if not audit.run(json.loads(snap.read_text()))["ok"]:
            raise AssertionError("saved snapshot did not replay")
        if subprocess.run(args, check=False, capture_output=True, timeout=30).returncode != 1:
            raise AssertionError("existing snapshot must not be overwritten")
        whole = args[:5] + ["--all-batches", "--slice", "10:3", "--summary"]
        proc = subprocess.run(whole, check=True, text=True, capture_output=True, timeout=30)
        if json.loads(proc.stdout)["lean"]["chunks"] != [[10, 1], [0, 2]]:
            raise AssertionError("whole-column query did not preserve chunk boundaries")
        demo, good, bad = (root / n for n in ("source.arrow", "good.parquet", "bad.parquet"))
        subprocess.run(
            [
                sys.executable,
                audit.ROOT / "scripts" / "make_demo.py",
                demo,
                "--correct",
                good,
                "--wrong-mask",
                bad,
            ],
            check=True,
            timeout=30,
        )
        compare = [
            sys.executable,
            audit.ROOT / "scripts" / "audit.py",
            demo,
            "--column",
            "event",
            "--slice",
            "7:3",
            "--trace",
            "--candidate",
        ]
        proc = subprocess.run(compare + [good], capture_output=True, text=True, timeout=30, check=True)
        if not json.loads(proc.stdout)["lean"]["matches"]:
            raise AssertionError("correct IPC-to-Parquet slice rejected")
        proc = subprocess.run(compare + [bad], check=False, capture_output=True, text=True, timeout=30)
        if proc.returncode != 1 or json.loads(proc.stdout)["lean"]["error"]["row"] != 1:
            raise AssertionError("failed to identify incorrect IPC-to-Parquet mask")


def empty_schema_tests():
    """A zero-batch file must make the same type decision as a populated one."""
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "empty.arrow"
        for ty, supported in [
            (pa.float64(), False),
            (pa.list_(pa.float64()), False),
            (pa.large_list(pa.list_(pa.binary(4))), False),
            (pa.large_list(pa.list_(pa.int16())), True),
        ]:
            chunks = pa.chunked_array([], type=ty)
            try:
                result = audit.check_array(chunks, [])
            except ValueError as err:
                if supported or "unsupported Arrow type" not in str(err):
                    raise
            else:
                if not supported or result["lean"]["values"] != []:
                    raise AssertionError(f"unexpected check of zero chunks for {ty}")
            with pa.ipc.new_file(str(path), pa.schema([("x", ty)])):
                pass
            args = [sys.executable, audit.ROOT / "scripts/audit.py", path, "--column", "x", "--all-batches"]
            for extra in ([], ["--candidate", path]):
                proc = subprocess.run(args + extra, text=True, capture_output=True, timeout=30)
                if supported:
                    if proc.returncode or not json.loads(proc.stdout)["ok"]:
                        raise AssertionError(proc)
                elif proc.returncode != 1 or "unsupported Arrow type" not in proc.stderr:
                    raise AssertionError(f"zero-batch file of type {ty} was not rejected: {proc}")
    print("Zero-batch columns and candidates checked for four primitive and nested types")


def explicit_rejections():
    for ty in (
        pa.float64(),
        pa.dictionary(pa.uint8(), pa.string()),
        pa.dictionary(pa.int8(), pa.string(), ordered=True),
        pa.dictionary(pa.int16(), pa.int32()),
        pa.list_(pa.dictionary(pa.int8(), pa.string())),
        pa.binary(4),
        pa.list_(pa.int32(), 2),
        pa.list_view(pa.uint8()),
        pa.struct([("x", pa.int32())]),
    ):
        try:
            audit.layout(ty)
        except ValueError:
            continue
        raise AssertionError(f"accidentally accepted {ty}")


if __name__ == "__main__":
    explicit_rejections()
    empty_schema_tests()
    differential()
    differential(chunked=True)
    candidate_tests()
    full_diff_tests()
    parquet_diff_test()
    file_tests()

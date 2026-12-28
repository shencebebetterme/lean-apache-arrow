#!/usr/bin/env python3
"""Dictionary snapshots checked against native decode, index lookup and buffer addresses."""

from __future__ import annotations

import itertools
import json
from pathlib import Path
import subprocess
import sys

import pyarrow as pa

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import audit

INDEX_TYPES = (pa.int8(), pa.int16(), pa.int32(), pa.int64())
VALUE_TYPES = (pa.binary(), pa.string(), pa.large_binary(), pa.large_string())


def labels(index_type, value_type, swapped):
    # The dictionary and the index array have unrelated offsets. Hidden key
    # bytes include a negative value and an out-of-bounds positive value.
    table = ["蓝", None, "red", "", "蓝"] if swapped else ["red", None, "蓝", "", "red"]
    dictionary = pa.array(["skip", *table, "skip"], type=value_type).slice(1, 5)
    words = [0] * 7 + [0, -1, 1, 2, 3, 4, 1, 99, 2]
    data = b"".join(i.to_bytes(index_type.byte_width, "little", signed=True) for i in words)
    indices = pa.Array.from_buffers(
        index_type, len(words), [pa.py_buffer(b"\x80\xbe"), pa.py_buffer(data)]
    ).slice(7)
    return pa.DictionaryArray.from_arrays(indices, dictionary)


def addresses(array):
    buffers = [*array.indices.buffers(), *array.dictionary.buffers()]
    return tuple((b.address, b.size) if b is not None else None for b in buffers)


def lookup(array):
    """Independent of both Lean and the native dictionary_decode kernel."""
    parts = array.chunks if isinstance(array, pa.ChunkedArray) else [array]
    result = []
    for part in parts:
        table = part.dictionary.to_pylist()
        result.extend(None if i is None else table[i] for i in part.indices.to_pylist())
    return result


def slice_tests():
    cases = 0
    steps = 0
    for index_type, value_type in itertools.product(INDEX_TYPES, VALUE_TYPES):
        a, b = [labels(index_type, value_type, swap) for swap in (False, True)]
        for part in a, b:
            if len(addresses(part)) != 5 or audit.buffer_ids(part) != addresses(part):
                raise AssertionError("missing dictionary or index buffers")
            if part.dictionary.offset != 1 or part.offset != 7:
                raise AssertionError("expected nonzero physical offsets")
        source = pa.chunked_array([a.slice(0, 4), a.slice(4, 0), b.slice(4)])
        for array in a, source:
            inputs, references = [], []
            rows = lookup(array)
            for start, count in itertools.product(range(11), repeat=2):
                plan = [(start, count)]
                if (start + count) % 4 == 0:
                    plan.append((1, 4))
                inputs.append(json.dumps(audit.snapshot(array, plan)))
                if isinstance(array, pa.ChunkedArray):
                    ref = audit.expected_chunks(array, plan, trace=True)
                else:
                    selected = audit.sliced(array, plan)
                    if addresses(selected) != addresses(array):
                        raise AssertionError("slice changed a native address")
                    if (selected.dictionary.offset, len(selected.dictionary)) != (1, 5):
                        raise AssertionError("slice rewrote the dictionary window")
                    ref = audit.expected(selected, trace=True)
                expected = rows
                for off, size in plan:
                    expected = expected[off : off + size]
                if audit.normalized(expected) != ref["values"]:
                    raise AssertionError("native dictionary_decode disagrees with index lookup")
                if ref["decoded_null_count"] != expected.count(None):
                    raise AssertionError("native decoded null count disagrees with index lookup")
                references.append(ref)
                steps += len(plan)
            proc = subprocess.run(
                [audit.EXE, "--jsonl", "--trace"], input="\n".join(inputs) + "\n",
                capture_output=True, text=True, timeout=30, check=True,
            )
            for raw, expected in zip(proc.stdout.splitlines(), references, strict=True):
                audit.compare(expected, json.loads(raw))
                cases += 1
    print(f"DictionaryArray | 16 index/value type pairs | {cases} slice cases | {steps} native slice steps")


def candidate_tests():
    cases = 0
    for index_type, value_type in itertools.product(INDEX_TYPES, VALUE_TYPES):
        a, b = [labels(index_type, value_type, swap) for swap in (False, True)]
        source = pa.chunked_array([a.slice(0, 4), a.slice(4, 0), b.slice(4)])
        steps = [(1, 8), (0, 7)]
        expected = lookup(source)[1:8]
        plain = pa.array(expected, type=value_type)
        # Collapse duplicates. A valid key to a null entry replaces every null index.
        table = pa.array(["蓝", "red", "", None], type=value_type)
        key_map = {val: i for i, val in enumerate(table.to_pylist())}
        keys = pa.array([key_map[v] for v in expected], type=pa.int16())
        remapped = pa.DictionaryArray.from_arrays(keys, table)
        stale = pa.DictionaryArray.from_arrays(b.indices, a.dictionary)
        wrong = pa.chunked_array([a.slice(1, 3), stale.slice(4, 4)])
        if lookup(wrong) == expected:
            raise AssertionError("stale dictionary must change at least one value")
        for candidate in plain, remapped, wrong:
            selected = audit.check_candidate(source, steps, candidate, trace=True, diff_limit=2)["lean"]
            actual = candidate.to_pylist() if candidate is plain else lookup(candidate)
            different = [i for i, (x, y) in enumerate(zip(expected, actual, strict=True)) if x != y]
            if selected["diff"]["rows"] != different[:2] or selected["diff"]["mismatch_count"] != len(different):
                raise AssertionError("unexpected dictionary mismatch report")
            if candidate is remapped and (selected["null_count"], selected["decoded_null_count"]) != (0, 4):
                raise AssertionError("recoding did not preserve decoded nulls")
            cases += 1
        # Also allow encoding a previously plain input.
        if not audit.check_candidate(plain, [], remapped, summary=True)["ok"]:
            raise AssertionError("encoding a plain input changed a row")
        cases += 1
    print(f"Dictionary comparisons | {cases} checks of remapping, plain columns and stale dictionaries")


def boundary_tests():
    for ty in INDEX_TYPES:
        capacity = 128 if ty == pa.int8() else 301
        table = pa.array([str(i) for i in range(capacity)])
        array = pa.DictionaryArray.from_arrays(pa.array([capacity - 1, None], type=ty), table)
        out = audit.check_array(array, [], trace=True)["lean"]
        if out["trace"][0]["dictionary"]["index"] != capacity - 1:
            raise AssertionError("wide dictionary key decoded incorrectly")
        empty = pa.DictionaryArray.from_arrays(pa.array([None, None], type=ty), pa.array([], type=pa.string()))
        if audit.check_array(empty, [], trace=True)["lean"]["values"] != [None, None]:
            raise AssertionError("all-null keys should permit an empty dictionary")
        for key in (-1, 2):
            values = pa.array(["a", "b"])
            indices = pa.array([key], type=ty)
            try:
                pa.DictionaryArray.from_arrays(indices, values)
            except pa.ArrowIndexError:
                pass
            else:
                raise AssertionError("invalid index accepted by native reader")
            spec = audit.column(indices)
            spec.update(type="dictionary", index_type=str(ty), dictionary=audit.column(values))
            reject = audit.run({"column": spec, "slices": [[0, 0]]})
            expected = "negative_index" if key < 0 else "index_out_of_bounds"
            if reject["error"]["code"] != expected:
                raise AssertionError(f"Lean should reject index {key} with {expected}")
    valid = pa.chunked_array([], type=pa.dictionary(pa.int8(), pa.string()))
    if not audit.check_candidate(valid, [], valid, diff_limit=0)["ok"]:
        raise AssertionError("empty dictionary column rejected")
    for ty in [pa.dictionary(pa.int8(), pa.int32()), pa.list_(pa.dictionary(pa.int8(), pa.string()))]:
        try:
            audit.snapshot(pa.chunked_array([], type=ty), [])
        except ValueError:
            pass
        else:
            raise AssertionError(f"unsupported zero-chunk dictionary layout {ty}")
    print("Dictionary bounds | nulls, empty dictionaries, wide keys, negative and out-of-range keys")


if __name__ == "__main__":
    slice_tests()
    candidate_tests()
    boundary_tests()

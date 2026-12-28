#!/usr/bin/env python3
"""Exercise physical List windows and partitioned token joins against PyArrow."""

import itertools
import json
import random
import struct
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

import pyarrow as pa
import pyarrow.compute as pc
import pyarrow.parquet as pq
from keyed_diff import call, fragments

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.audit import buffer_ids
from scripts.keyed import check_keyed


def shared_lists(rows, *, large, child_offset):
    """An independently sliced child and a parent crossing bitmap byte 0."""
    values = [None, -1]
    offsets = [0] * 7 + [len(values)]
    for row in rows:
        values.extend(row)
        offsets.append(len(values))
    values.append(None)
    offsets.append(len(values))
    child = pa.array([None] * child_offset + values, type=pa.int32()).slice(child_offset)
    cls, ty = (pa.LargeListArray, pa.int64()) if large else (pa.ListArray, pa.int32())
    full = cls.from_arrays(pa.array(offsets, ty), child, mask=pa.array([True]*7 + [False]*len(rows) + [True]))
    return full, full.slice(7, len(rows))


def write(path, ids, rows):
    pq.write_table(pa.table({"request_id": pa.array(ids, pa.int64()),
                             "tokens": pa.array(rows, pa.list_(pa.int32()))}), path, row_group_size=2)


class TokenDiff(unittest.TestCase):
    def test_independent_child_offsets(self):
        for large in (False, True):
            x, a = shared_lists([[10, 11, 12], [], [0, 99]], large=large, child_offset=9)
            y, b = shared_lists([[0, 99], [], [10, 11]], large=large, child_offset=3)
            for full, sliced in ((x, a), (y, b)):
                self.assertEqual(buffer_ids(full), buffer_ids(sliced))
                self.assertEqual(sliced.offset, 7)
                self.assertEqual(sliced.offsets[0].as_py(), 2)
            ids = pa.array([2**64-1, 9, 0], type=pa.uint64())
            other = pc.take(ids, [2, 1, 0])
            left = pa.chunked_array([a.slice(0, 0), a.slice(0, 1), a.slice(1)])
            right = pa.chunked_array([b.slice(0, 2), b.slice(2), b.slice(3)])
            result = check_keyed(ids, left, other, right, tokens=True, trace=True)["lean"]
            tokens = result["tokens"]
            self.assertEqual(tokens["first"]["id"], 2**64-1)
            self.assertEqual(tokens["first"]["kind"], "early_stop")
            self.assertEqual(tokens["first"]["index"], 2)
            addr = tokens["addresses"]
            self.assertIsNone(addr["actual"])
            self.assertEqual(addr["expected"], {
                "chunk": 1, "child_offset": 9, "index": 13, "bytes": [52, 56],
                "parent_index": 7, "children": [2, 5],
            })
            value, = struct.unpack_from("<i", a.values.buffers()[1], addr["expected"]["bytes"][0])
            self.assertEqual(value, tokens["first"]["expected"])
            reverse = check_keyed(other, right, ids, left, tokens=True, trace=True)["lean"]["tokens"]
            self.assertEqual(reverse["first"]["kind"], "extra_suffix")
            self.assertEqual(reverse["addresses"], {"actual": addr["expected"], "expected": None})

    def test_chunk_boundaries_and_long_common_prefixes(self):
        rng = random.Random(15567)
        for ty in (pa.list_(pa.int32()), pa.large_list(pa.int32())):
            for n in (0, 1, 7, 128, 511):
                ids = rng.sample(range(-2**59, 2**59), n)
                order = rng.sample(range(n), n)
                expected = [[rng.randrange(2**31) for _ in range(rng.randrange(33))] for _ in ids]
                actual = []
                for i, seq in enumerate(expected):
                    if i % 4 == 0:
                        actual.append(seq + [0])
                    elif i % 4 == 1:
                        actual.append(seq[:-1])
                    elif i % 4 == 2:
                        actual.append([(t ^ 1) if j == 0 else t for j, t in enumerate(seq)])
                    else:
                        actual.append(seq)
                rows = [i for i in range(n) if expected[i] != actual[i]]
                lean = check_keyed(
                    fragments(ids, pa.int64(), rng), fragments(expected, ty, rng),
                    fragments([ids[i] for i in order], pa.int64(), rng),
                    fragments([actual[i] for i in order], ty, rng),
                    tokens=True, trace=True, diff_limit=n, take_indices=True,
                )["lean"]
                self.assertEqual(lean["diff"]["rows"], rows)
                self.assertEqual(lean["take_indices"], [order.index(i) for i in range(n)])
                for i, d in zip(rows, lean["tokens"]["changes"], strict=True):
                    j = sum(1 for _ in itertools.takewhile(lambda xy: xy[0] == xy[1], zip(expected[i], actual[i])))
                    self.assertEqual((d["row"], d["candidate_row"], d["id"], d["index"]), (i, order.index(i), ids[i], j))
        prefix = list(range(32768))
        ids = pa.array([0], pa.int64())
        a, b = (pa.array([prefix + [i]], pa.list_(pa.int32())) for i in (1, 0))
        r = check_keyed(ids, a, ids, b, tokens=True, diff_limit=0, summary=True)
        self.assertEqual(r["lean"]["tokens"]["first"]["index"], len(prefix))
        self.assertEqual(r["lean"]["tokens"]["changes"], [])

    def test_validate_visible_tokens_and_typed_empty_columns(self):
        ids = pa.array([0, 1], pa.int64())
        ty = pa.list_(pa.int32())
        good = pa.array([[0], []], ty)
        for raw, code in (
            ([[0], None], "null_sequence"), ([[], [None]], "null_token"), ([[], [-1]], "negative_token"),
        ):
            bad = pa.array(raw, ty)
            result = check_keyed(ids, good, pc.take(ids, [1, 0]), bad, tokens=True, trace=True)
            self.assertEqual(result["lean"]["error"]["code"], code)
            self.assertEqual(result["lean"]["error"]["row"], 1)
            self.assertNotIn("diff", result["lean"])
            self.assertNotIn("tokens", result["lean"])
        empty = pa.chunked_array([], type=ty)
        keys = pa.chunked_array([], type=pa.int64())
        self.assertIsNone(check_keyed(keys, empty, keys, empty, tokens=True)["lean"]["tokens"]["first"])
        for other in (pa.int32(), pa.list_(pa.uint32()), pa.list_(pa.int64()),
                      pa.list_(pa.int32(), 2), pa.large_list(pa.int32())):
            with self.assertRaises(ValueError):
                check_keyed(keys, empty, keys, pa.chunked_array([], type=other), tokens=True)

    def test_sharded_parquet_and_stream_certificate(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            x, p, q = [root / name for name in ("reference.arrow", "p.parquet", "q.parquet")]
            ids = [10, 3, 5, 99, 7]
            expected = [[0, 1, 99], [], [88], [1], [7, 8, 9]]
            source = pa.table({"sample_id": ids, "result": pa.array(expected, pa.list_(pa.int32()))})
            with pa.OSFile(str(x), "wb") as out, pa.ipc.new_stream(out, source.schema) as stream:
                stream.write_table(source, max_chunksize=2)
            write(p, [3, 7], [[0], [7, 8, 9]])
            write(q, [10, 99, 5], [[0, 1], [1], [89]])
            args = [x, "--id", "sample_id", "--column", "result", "--candidate", p, "--candidate", q,
                    "--candidate-id", "request_id", "--candidate-column", "tokens", "--tokens", "--trace"]
            plan = root / "gather.arrow"
            proof = root / "replay"
            result = call(*args, "--batch-size", "1", "--diff-limit", "0", "--summary",
                          "--certify", proof, "--save-take", plan, cwd=root, expected=1)
            self.assertEqual(result["lean"]["tokens"]["changes"], [])
            self.assertEqual(result["lean"]["tokens"]["first"]["kind"], "early_stop")
            self.assertEqual(result["certificate"]["diff"]["rows"], [0, 1, 2])
            for fields in (result["lean"]["tokens"], result["certificate"]["tokens"]):
                for d in [fields["first"], *fields["changes"]]:
                    self.assertFalse({"id", "expected", "actual"}.intersection(d))
            full = json.loads((proof / "report.json").read_bytes())
            self.assertEqual([d["id"] for d in full["tokens"]["changes"]], [10, 3, 5])
            self.assertIsNone(full["tokens"]["first"]["actual"])
            self.assertEqual(full["tokens"]["first"]["expected"], 99)
            self.assertEqual(len(full["roots"]), 15)
            take = pa.ipc.open_file(str(plan)).read_all()["candidate_row"]
            self.assertEqual(take.to_pylist(), [2, 0, 4, 3, 1])
            aligned = pc.take(pa.concat_tables([pq.read_table(p), pq.read_table(q)]), take)
            self.assertEqual(aligned["request_id"].to_pylist(), ids)
            # The repaired output is shuffled in the same way.
            write(p, [3, 7], [[], [7, 8, 9]])
            write(q, [10, 99, 5], [[0, 1, 99], [1], [88]])
            matched = call(*args, "--certify", root / "fixed", cwd=root)
            self.assertTrue(matched["certificate"]["matches"])
            self.assertEqual(matched["certificate"]["tokens"]["changes"], [])
            self.assertEqual(matched["certificate"]["tokens"], matched["lean"]["tokens"])
            for keys, values, code in (
                ([3], [[]], "missing_id"),
                ([3, 3], [[], []], "duplicate_id"),
                ([3, 7], [None, [7]], "null_sequence"),
                ([3, 7], [[], [7, None]], "null_token"),
            ):
                write(p, keys, values)
                bad = root / "invalid"
                order = root / "bad.arrow"
                failure = call(*args, "--certify", bad, "--save-take", order, cwd=root, expected=2)
                self.assertEqual(failure["lean"]["error"]["code"], code)
                self.assertNotIn("certificate", failure)
                self.assertFalse(order.exists() or bad.exists())


if __name__ == "__main__":
    unittest.main()

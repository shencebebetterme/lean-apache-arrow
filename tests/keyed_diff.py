#!/usr/bin/env python3
"""Compare by-ID reports with PyArrow.take, IPC streams and Parquet writebacks."""

import hashlib
import itertools
import json
import random
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

import pyarrow as pa
import pyarrow.compute as pc
import pyarrow.parquet as pq

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts.keyed import _save_take, check_files, check_keyed
from scripts.verify_keyed import verify


def fragments(xs, ty, rng):
    n = len(xs)
    cuts = [0, 0, *sorted(rng.randrange(n + 1) for _ in range(4)), n, n]
    shared = pa.array([None] * 7 + xs + [None], type=ty)
    return pa.chunked_array([shared.slice(i + 7, j - i) for i, j in itertools.pairwise(cuts)])


def call(*args, cwd, expected=0):
    result = subprocess.run(
        [sys.executable, ROOT / "scripts/keyed.py", *args], cwd=cwd,
        capture_output=True, check=False, timeout=180,
    )
    if result.returncode != expected:
        raise AssertionError((result.returncode, result.stderr[:500], result.stdout[:500]))
    return json.loads(result.stdout) if result.stdout else None


class KeyedArrow(unittest.TestCase):
    def test_independent_chunks(self):
        rng = random.Random(847191)
        types = [
            (pa.int8(), pa.int32(), [1, None, 0, -1]),
            (pa.bool_(), pa.bool_(), [True, False, None]),
            (pa.binary(), pa.binary(), [b"\x00", b"abc", None, b""]),
            (pa.large_string(), pa.large_string(), ["", "蓝", "beta", None]),
            (pa.list_(pa.int8()), pa.list_(pa.int8()), [None, [], [None], [-1], [1, 2]]),
        ]
        for ty, other_ty, options in types:
            for n in (0, 1, 7, 9, 63, 129, 511):
                ids = rng.sample(range(2**53, 2**53 + 10000), n)
                values = rng.choices(options, k=n)
                order = rng.sample(range(n), n)
                actual = list(values)
                for i in range(0, n, 11):
                    actual[i] = options[(options.index(actual[i]) + 1) % len(options)]
                report = check_keyed(
                    fragments(ids, pa.int64(), rng), fragments(values, ty, rng),
                    fragments([ids[i] for i in order], pa.uint64(), rng),
                    fragments([actual[i] for i in order], other_ty, rng),
                    diff_limit=5, trace=True, summary=n % 3 == 0, take_indices=True,
                )["lean"]
                self.assertEqual(report["take_indices"], [order.index(i) for i in range(n)])
                rows = list(range(0, n, 11))
                self.assertEqual(report["diff"]["mismatch_count"], len(rows))
                self.assertEqual(report["diff"]["rows"], rows[:5])
                self.assertEqual(report["moved_count"], sum(i != j for i, j in enumerate(order)))
                if n:
                    self.assertEqual(report["error"]["candidate_row"], order.index(0))

    def test_dictionary_and_empty_shape(self):
        a = pa.DictionaryArray.from_arrays(
            pa.array([0, 1, None, 2, 3], pa.int8()), pa.array(["a", None, "", "b"])
        )
        ids = pa.array([15, 11, 14, 12, 13], pa.int16())
        actual = pa.array([None, "", "b", None, "a"])
        report = check_keyed(ids, a, pa.array([11, 12, 13, 14, 15]), actual)
        self.assertTrue(report["ok"])
        empty = pa.chunked_array([], type=pa.int8())
        self.assertTrue(check_keyed(empty, empty, empty, empty)["ok"])
        with self.assertRaises(ValueError):
            check_keyed(pa.array([], pa.float32()), empty, empty, empty)
        with self.assertRaises(ValueError):
            check_keyed(empty, empty, empty, pa.chunked_array([], type=pa.bool_()))
        for limit in (-1, 1 << 63, True, None, "1"):
            with self.assertRaises(ValueError):
                check_keyed(empty, empty, empty, empty, diff_limit=limit)

    def test_invalid_join(self):
        ids = pa.array([8, 2, 0, 1])
        pred = pa.array([None, 1, 2, 3])
        for other, values, code in (
            (pa.array([8, None, 0, 1]), pred, "null_id"),
            (pa.chunked_array([[1, 0], [2, 1]]), pred, "duplicate_id"),
            (ids.slice(1), pred.slice(1), "missing_id"),
            (pa.array([8, -1, 0, 1]), pred, "unexpected_id"),
            (ids, pred.slice(1), "column_length"),
        ):
            report = check_keyed(ids, pred, other, values)["lean"]
            self.assertEqual(report["error"]["code"], code)
            self.assertNotIn("diff", report)

    def test_trailing_ipc(self):
        # A second stream contains duplicate IDs and must never disappear.
        table = pa.table({"id": [3, 4], "label": [7, 9]})
        output = pa.BufferOutputStream()
        with pa.ipc.new_stream(output, table.schema) as writer:
            writer.write_table(table)
        raw = output.getvalue().to_pybytes()
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "joined.arrow"
            for tail in (raw, b"\n"):
                path.write_bytes(raw + tail)
                with self.assertRaisesRegex(ValueError, "trailing bytes"):
                    check_files(path, [path], id_column="id", column="label")

    def test_file_writeback(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            source, p1, p2, saved, proof = [
                root / name for name in ("原表.arrow", "p1.parquet", "p2.parquet", "saved.json", "certified")
            ]
            table = pa.table({"id": [9, 1, 3, 8, 2], "y": pa.array([0, 1, None, 3, 4], pa.int8())})
            with pa.OSFile(str(source), "wb") as file, pa.ipc.new_stream(file, table.schema) as stream:
                stream.write_table(table, max_chunksize=2)

            def write(path, ids, values):
                pq.write_table(pa.table({"key": ids, "label": pa.array(values, pa.int32())}), path,
                               row_group_size=1)

            write(p1, [3, 8], [None, 3])
            write(p2, [9, 2, 1], [0, 4, 1])
            base = [source, "--id", "id", "--column", "y", "--candidate-id", "key",
                    "--candidate-column", "label", "--candidate", p1, "--candidate", p2]
            plan = root / "gather.arrow"
            report = call(*base, "--batch-size", "1", "--save-take", plan, cwd=root)
            self.assertTrue(report["ok"])
            self.assertNotIn("take_indices", report["lean"])
            self.assertEqual(plan.stat().st_mode & 0o077, 0)
            take = pa.ipc.open_file(str(plan)).read_all()["candidate_row"]
            self.assertEqual(take.type, pa.int64())
            self.assertEqual(take.to_pylist(), [2, 4, 0, 1, 3])
            candidate = pa.concat_tables([pq.read_table(p) for p in (p1, p2)])
            aligned = pc.take(candidate, take)
            self.assertEqual(aligned["key"], table["id"])
            self.assertEqual(aligned["label"], table["y"].cast(pa.int32()))
            self.assertIsNone(call(*base, "--save-take", plan, cwd=root, expected=2))
            self.assertEqual(report["lean"]["moved_count"], 5)
            result = check_files(source, [p2, p1], id_column="id", column="y",
                                 candidate_id="key", candidate_column="label", take_indices=True)
            self.assertEqual(result["lean"]["moved_count"], 4)
            self.assertEqual(result["lean"]["take_indices"], [0, 2, 3, 4, 1])
            bad = root / "rejected.arrow"
            rejected = call(*base, "--candidate", p1, "--certify", proof, "--save-take", bad,
                            cwd=root, expected=2)
            self.assertFalse(bad.exists())
            self.assertEqual(rejected["lean"]["error"]["code"], "duplicate_id")
            self.assertNotIn("certificate", rejected)
            self.assertFalse(proof.exists())
            write(p1, [3, 8], [0, None])
            report = call(*base, "--save", saved, "--certify", proof, "--diff-limit", "0", "--trace",
                          "--save-take", bad, cwd=root, expected=1)
            self.assertEqual(pa.ipc.open_file(str(bad)).read_all()["candidate_row"], take)
            cert = report["certificate"]
            self.assertEqual(report["lean"]["diff"]["rows"], [])
            self.assertEqual(cert["diff"]["rows"], [2, 3])
            self.assertEqual(cert["moved_count"], 5)
            self.assertEqual(report["lean"]["error"]["candidate_row"], 0)
            self.assertEqual((proof / "snapshot.json").read_bytes(), saved.read_bytes())
            self.assertEqual(hashlib.sha256(saved.read_bytes()).hexdigest(), cert["snapshot_sha256"])
            self.assertEqual(json.loads((proof / "report.json").read_text()), cert)
            self.assertEqual(saved.stat().st_mode & 0o077, 0)
            raw, code = saved.read_bytes(), (proof / "Proof.lean").read_bytes()
            args = {"expected": source, "candidates": [p1, p2], "id_column": "id", "column": "y",
                    "candidate_id": "key", "candidate_column": "label", "take": bad}
            _, checked = verify(raw, code, **args)
            self.assertEqual(checked, {k: v for k, v in cert.items() if k != "declarations"})
            self.assertEqual(checked["files"]["candidate"]["sha256"],
                             [hashlib.sha256(p.read_bytes()).hexdigest() for p in (p1, p2)])
            with self.assertRaisesRegex(ValueError, "certificate mismatch"):
                verify(raw, code)
            with self.assertRaisesRegex(ValueError, "source mismatch"):
                verify(raw, code, **(args | {"candidates": [p2, p1]}))
            wrong = root / "wrong.arrow"
            _save_take(wrong, [1, 2, 3, 4, 0])
            with self.assertRaisesRegex(ValueError, "take mismatch"):
                verify(raw, code, **(args | {"take": wrong}))
            # Keep the exact selected cells while changing the file bytes.
            second = root / "second.parquet"
            pq.write_table(pq.read_table(p2).replace_schema_metadata({b"x": b"y"}), second, row_group_size=1)
            with self.assertRaisesRegex(ValueError, "certificate mismatch"):
                verify(raw, code, **(args | {"candidates": [p1, second]}))
            # A newly emitted proof of a different snapshot still fails this file check.
            forged = json.loads(raw)
            forged["expected"]["values"] = forged["candidate"]["values"]
            altered = json.dumps(forged).encode()
            detached, _ = verify(altered, None)
            with self.assertRaisesRegex(ValueError, "source mismatch"):
                verify(altered, detached, **args)
            self.assertIsNone(call(*base, "--save", saved, cwd=root, expected=2))
            for bad in (["--batch-size", "0"], ["--column", "id"], ["--candidate-id", "oops"]):
                self.assertIsNone(call(*base, *bad, cwd=root, expected=2))


if __name__ == "__main__":
    unittest.main()

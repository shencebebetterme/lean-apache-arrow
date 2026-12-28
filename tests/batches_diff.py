#!/usr/bin/env python3
"""Compare batch witnesses against explicit sets and real partitioned Arrow exports."""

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
from keyed_diff import ROOT, fragments

from scripts.batches import check_batches, check_files


def call(*args, cwd, expected=0):
    proc = subprocess.run(
        [sys.executable, ROOT / "scripts/batches.py", *args], cwd=cwd,
        capture_output=True, check=False, timeout=240,
    )
    if proc.returncode != expected:
        raise AssertionError((proc.returncode, proc.stderr[:500], proc.stdout[:500]))
    return json.loads(proc.stdout) if proc.stdout else None


def groups(xs):
    result = {}
    for i, x in enumerate(xs):
        result.setdefault(x, set()).add(i)
    return result


class BatchArrow(unittest.TestCase):
    def test_sliced_id_columns_and_distinct_types(self):
        rng = random.Random(704)
        for n in (0, 1, 8, 127, 512, 4097):
            ids = rng.sample(range(2**63 + 1, 2**63 + 999999), n)
            indices = rng.sample(range(n), n)
            before = [-(i // 8) for i in range(n)]
            after = [2**63 + i // 8 for i in range(n)]
            if n > 8:
                after[0], after[-1] = after[-1], after[0]
                for j in range(2, n, 19):
                    after[j] += 100000
            base = rng.choices([0, 1, None], k=n)
            actual = [v if i % 7 else 300 for i, v in enumerate(base)]
            ref = [fragments(ids, pa.uint64(), rng), fragments(before, pa.int16(), rng),
                   fragments(base, pa.int8(), rng)]
            other = [fragments([col[i] for i in indices], ty, rng) for col, ty in (
                (ids, pa.uint64()), (after, pa.uint64()), (actual, pa.int32()),
            )]
            result = check_batches(*ref, *other, trace=True, take_indices=True, diff_limit=n)
            lean = result["lean"]
            source, worker = groups(before), groups(after)
            changed = [i for i in range(n) if source[before[i]] != worker[after[i]]]
            predicted = [i for i in range(n) if base[i] != actual[i]]
            inverse = {pos: j for j, pos in enumerate(indices)}
            self.assertEqual(lean["take_indices"], [inverse[i] for i in range(n)])
            self.assertEqual(lean["diff"]["rows"], predicted)
            self.assertEqual(lean["batches"]["rows"], changed)
            self.assertEqual(lean["batches"]["overlap_rows"], sorted(set(predicted) & set(changed)))
            for d, i in zip(lean["batches"]["changes"], changed, strict=True):
                lost, gained = source[before[i]] - worker[after[i]], worker[after[i]] - source[before[i]]
                self.assertEqual((d["id"], d["row"], d["candidate_row"]), (ids[i], i, inverse[i]))
                self.assertEqual(d["missing_id"], ids[min(lost)] if lost else None)
                self.assertEqual(d["added_id"], ids[min(gained)] if gained else None)

    def test_empty_and_rejected_inputs(self):
        ids = pa.array([8, 9], pa.int64())
        labels = pa.array([3, 3], pa.int8())
        out = pa.array([None, "yes"], pa.string())
        empty = pa.chunked_array([], type=pa.int8())
        self.assertTrue(check_batches(empty, empty, empty, empty, empty, empty)["ok"])
        for other_ids, groups, candidate, code in (
            (ids, pa.array([2, None], pa.int64()), out, "null_batch_id"),
            (ids, labels.slice(1), out, "batch_length"),
            (ids, labels, out.slice(1), "column_length"),
            (pa.array([8, 8]), labels, out, "duplicate_id"),
            (pa.array([None, 9]), labels, out, "null_id"),
            (pa.array([8, 10]), labels, out, "missing_id"),
        ):
            result = check_batches(ids, labels, out, other_ids, groups, candidate, trace=True)
            self.assertEqual(result["lean"]["error"]["code"], code)
            self.assertNotIn("diff", result["lean"])
            self.assertNotIn("batches", result["lean"])
        for invalid in (pa.array([True, False]), pa.array([3., 3.]), pa.array(["a", "b"])):
            with self.assertRaises(ValueError):
                check_batches(ids, invalid, out, ids, labels, out)
        for limit in (-1, None, True, 1 << 63):
            with self.assertRaises(ValueError):
                check_batches(ids, labels, out, ids, labels, out, diff_limit=limit)

    def test_many_renamed_calls_and_late_overlap(self):
        # One lost/gained pair in 12,500 batches. An accidental per-row
        # rebuild of both lookup indexes is prohibitively slow at this size.
        n = 100_000
        worker = list(range(n))
        worker[0], worker[-8] = worker[-8], worker[0]
        report = check_batches(
            pa.array(range(n), pa.int64()),
            pa.array([i // 8 for i in range(n)], pa.int32()),
            pa.array([0] * n, pa.int8()),
            pa.array(worker, pa.int64()),
            pa.array([-1 - i // 8 for i in range(n)], pa.int32()),
            pa.array([0] * (n - 1) + [1], pa.int8()), trace=True, diff_limit=0,
        )
        lean = report["lean"]
        self.assertEqual((lean["moved_count"], lean["diff"]["mismatch_count"]), (2, 1))
        batches = lean["batches"]
        self.assertEqual((batches["mismatch_count"], batches["overlap_count"]), (16, 1))
        self.assertEqual(batches["changes"], [])
        focus = batches["first_overlap"]
        self.assertEqual((focus["id"], focus["missing_id"], focus["added_id"]), (n - 1, n - 8, 0))

    def test_split_and_merge(self):
        ids = pa.array(range(10000), pa.int64())
        a = pa.array([3]*len(ids), pa.int8())
        b = pa.array([i % 2 for i in range(len(ids))], pa.int8())
        output = pa.array([None]*len(ids), pa.int8())
        for x, y, lost, gained in ((a, b, True, False), (b, a, False, True)):
            report = check_batches(ids, x, output, ids, y, output, diff_limit=0)
            lean = report["lean"]
            self.assertTrue(lean["predictions_match"])
            self.assertFalse(lean["batches_match"])
            self.assertEqual(lean["batches"]["mismatch_count"], len(ids))
            self.assertEqual(lean["batches"]["changes"], [])
            self.assertIsNone(lean["batches"]["first_overlap"])
            self.assertEqual(lean["batches"]["first"]["lost_peer"], lost)
            self.assertEqual(lean["batches"]["first"]["gained_peer"], gained)

    def test_partitioned_cli_and_certificate(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            source, p, q = [root / name for name in ("计划.arrow", "first.parquet", "second.parquet")]
            x = pa.table({"id": [527, 520, 0, 1], "batch": [65, 65, 0, 0],
                          "label": pa.array([0, 1, 1, 0], pa.int8())})
            with pa.OSFile(str(source), "wb") as file, pa.ipc.new_stream(file, x.schema) as stream:
                stream.write_table(x, max_chunksize=3)

            def write(path, keys, labels, values):
                pq.write_table(pa.table({"request": keys, "call": pa.array(labels, pa.int32()),
                                         "class": pa.array(values, pa.int32())}), path, row_group_size=1)

            # The true groups cross files. Batch IDs are local to a whole run.
            write(p, [1, 527], [-2, -1], [0, 0])
            write(q, [520, 0], [-1, -2], [1, 1])
            base = [source, "--id", "id", "--column", "label", "--batch-id", "batch",
                    "--candidate", p, "--candidate", q, "--candidate-id", "request",
                    "--candidate-column", "class", "--candidate-batch-id", "call"]
            self.assertTrue(call(*base, "--batch-size", "1", cwd=root)["ok"])
            write(p, [1, 527], [-2, -1], [0, 1])
            write(q, [520, 0], [-2, -1], [1, 1])
            order, proof, snapshot = root / "order.arrow", root / "proof", root / "physical.json"
            report = call(*base, "--diff-limit", "0", "--summary", "--trace", "--certify", proof,
                          "--save", snapshot, "--save-take", order, cwd=root, expected=1)
            lean = report["lean"]
            self.assertEqual(lean["batches"]["mismatch_count"], 4)
            self.assertEqual(lean["batches"]["overlap_count"], 1)
            self.assertEqual(lean["batches"]["rows"], [])
            self.assertEqual(lean["diff"]["rows"], [])
            self.assertNotIn("id", lean["batches"]["first_overlap"])
            self.assertNotIn("value", lean["first_prediction"]["actual"])
            self.assertNotIn("id", report["certificate"]["batches"]["first"])
            self.assertEqual(report["certificate"]["batches"]["overlap_rows"], [0])
            self.assertEqual((proof / "snapshot.json").read_bytes(), snapshot.read_bytes())
            saved = json.loads((proof / "report.json").read_bytes())
            changed = saved["batches"]["first_overlap"]
            self.assertEqual((changed["id"], changed["missing_id"], changed["added_id"]), (527, 520, 0))
            take = pa.ipc.open_file(str(order)).read_all()["candidate_row"]
            original = pa.concat_tables([pq.read_table(p), pq.read_table(q)])
            self.assertEqual(pc.take(original["request"], take), x["id"])
            proof_source = (proof / "Proof.lean").read_text()
            self.assertIn("sourceBatchOrder", proof_source)
            self.assertIn("theorem firstPrediction", proof_source)
            bad = root / "rejected"
            result = call(*base, "--candidate", p, "--certify", bad, cwd=root, expected=2)
            self.assertEqual(result["lean"]["error"]["code"], "duplicate_id")
            self.assertFalse(bad.exists())
            write(q, [520, 0], [-2, None], [1, 1])
            bad_result = check_files(source, [p, q], id_column="id", batch_column="batch", column="label",
                                     candidate_id="request", candidate_batch="call", candidate_column="class")
            self.assertEqual(bad_result["lean"]["error"]["code"], "null_batch_id")
            for flags in (["--batch-size", "0"], ["--batch-id", "id"], ["--candidate-batch-id", "absent"]):
                self.assertIsNone(call(*base, *flags, expected=2, cwd=root))


if __name__ == "__main__":
    unittest.main()

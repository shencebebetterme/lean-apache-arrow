#!/usr/bin/env python3
"""Validate both directions of group membership and its link to output rows."""

import itertools
import json
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from test_certificates import elaborate
from test_cli import ROOT, batch, fixture, invoke
from test_keyed import run, vector


def table(keys, labels, predictions, *, sliced=False):
    return {
        "ids": {"column": vector(keys, 8, skip=1 if sliced else 0)},
        "batch_ids": {"chunks": [vector(labels[:1], 4), vector([], 4),
                                 vector(labels[1:], 4, skip=7)]} if sliced else {"column": vector(labels, 4)},
        "values": {"column": vector(predictions)},
    }


def example(*, regroup=True, stale=True):
    return {
        "expected": table([101, 102, 103, 104], [0, 0, 1, 1], [0, 1, 1, 0]),
        "candidate": table([103, 102, 101, 104], [10, 10, 11, 11] if regroup else [11, 10, 10, 11],
                           [1, 1, 0, int(stale)], sliced=True),
    }


class BatchTests(unittest.TestCase):
    def test_two_independent_decisions(self):
        self.assertEqual(json.loads(fixture("batches").read_text()), example())
        for regroup, stale in itertools.product((False, True), repeat=2):
            raw = example(regroup=regroup, stale=stale)
            for limit in (0, 1, 4, 6):
                r = run(raw, "--batches", "--trace", "--diff-limit", str(limit),
                        "--take-indices", status=int(regroup or stale))
                self.assertEqual(r["matches"], not (regroup or stale))
                self.assertEqual(r["predictions_match"], not stale)
                self.assertEqual(r["batches_match"], not regroup)
                self.assertEqual(r["take_indices"], [2, 1, 0, 3])
                self.assertEqual(r["moved_count"], 2)
                self.assertEqual(r["diff"]["rows"], ([3] if stale else [])[:limit])
                m = r["batches"]
                self.assertEqual(m["rows"], (list(range(4)) if regroup else [])[:limit])
                self.assertEqual(m["mismatch_count"], 4 * regroup)
                self.assertEqual(m["overlap_count"], int(regroup and stale))
                self.assertEqual(m["overlap_rows"], ([3] if regroup and stale else [])[:limit])
                if regroup and stale:
                    self.assertEqual(m["first_overlap"], {
                        "id": 104, "row": 3, "candidate_row": 3, "expected_batch": 1,
                        "actual_batch": 11, "expected_size": 2, "actual_size": 2,
                        "lost_peer": True, "gained_peer": True, "missing_id": 103, "added_id": 101,
                    })
                    self.assertEqual(r["first_prediction"]["expected"]["value"], 0)
                    self.assertEqual(r["first_prediction"]["actual"]["value"], 1)
                else:
                    self.assertIsNone(m["first_overlap"])
            summary = run(raw, "--batches", "--trace", "--summary", status=int(regroup or stale))
            if stale:
                self.assertNotIn("id", summary["first_prediction"])
                self.assertNotIn("value", summary["first_prediction"]["actual"])
            for d in summary["batches"]["changes"]:
                self.assertFalse({"id", "expected_batch", "actual_batch", "missing_id", "added_id"} & d.keys())

    def test_every_two_group_partition_pair(self):
        members = [-8, -10, 12, 2**63-1]
        order = [3, 0, 2, 1]
        cases, truth = [], []
        for a in itertools.product((5, -9), repeat=4):
            for b in itertools.product((-17, 5), repeat=4):
                left = table(members, a, [0, 0, 0, 0])
                right = table([members[i] for i in order], [b[i] for i in order], [0, 0, 0, 0])
                cases.append({"expected": left, "candidate": right})
                changed = []
                for i in range(4):
                    before = {j for j in range(4) if a[j] == a[i]}
                    after = {j for j in range(4) if b[j] == b[i]}
                    if before == after:
                        continue
                    lost, gained = before - after, after - before
                    changed.append({
                        "id": members[i], "row": i, "candidate_row": order.index(i),
                        "expected_batch": a[i], "actual_batch": b[i], "expected_size": len(before),
                        "actual_size": len(after), "lost_peer": bool(lost), "gained_peer": bool(gained),
                        "missing_id": members[min(lost)] if lost else None,
                        "added_id": members[min(gained)] if gained else None,
                    })
                truth.append(changed)
        results = batch(cases, "--by-id", "--batches", "--trace")
        for result, expected in zip(results, truth, strict=True):
            self.assertEqual(result["batches"]["changes"], expected)
            self.assertEqual(result["batches"]["overlap_rows"], [])
            self.assertEqual(result["ok"], not expected)
            self.assertTrue(result["predictions_match"])

    def test_invalid_batch_inputs(self):
        for side in ("expected", "candidate"):
            for ids, groups, code in (
                ([1, 2], [0], "batch_length"), ([1, 2], [None, 3], "null_batch_id"),
                ([1, 1], [1, 1], "duplicate_id"), ([1, None], [1, 1], "null_id"),
            ):
                base = table([1, 2], [0, 1], [0, 1])
                raw = {"expected": base, "candidate": base, side: table(ids, groups, [0, 1])}
                result = run(raw, "--batches", "--take-indices", status=2)
                self.assertEqual((result["error"]["code"], result["error"]["side"]), (code, side))
                self.assertFalse({"matches", "diff", "batches", "take_indices"} & result.keys())
                self.assertEqual(invoke("--by-id", "--batches", "--emit-lean", text=json.dumps(raw), status=2), "")
        raw = example()
        raw["expected"]["batch_ids"]["column"] = {"type": "bool", "length": 4, "data": "03"}
        self.assertEqual(run(raw, "--batches", status=2)["error"]["code"], "batch_layout")
        del raw["expected"]["batch_ids"]
        self.assertEqual(run(raw, "--batches", status=2)["error"]["code"], "input")
        self.assertEqual(run(example(), status=2)["error"]["code"], "input")
        for args in (["--batches"], ["--by-id", "--batches", "--batches"],
                     ["--by-id", "--batches", "--tokens"]):
            self.assertEqual(invoke(*args, status=2), "")

    def test_proof_and_false_peer(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp) / "result"
            proc = subprocess.run(
                [sys.executable, ROOT / "scripts/certify.py", "--batches", fixture("batches"), "--output", folder],
                cwd=tmp, capture_output=True, check=False, timeout=180,
            )
            self.assertEqual(proc.returncode, 1, proc.stderr[:500])
            result = json.loads(proc.stdout)
            self.assertEqual(result["batches"]["overlap_rows"], [3])
            self.assertEqual(len(result["roots"]), 19)
            self.assertIn("ArrowKeyedCase.batchGate", result["roots"])
            self.assertIn("ArrowKeyedCase.firstPrediction", result["roots"])
            code = (folder / "Proof.lean").read_text()
            prefix = code.split("theorem batchResult")[0] + "end ArrowKeyedCase\n"
            old = "⟨3, 3, (104), (1), (11), 2, 2, some (103), some (101)⟩"
            self.assertEqual(prefix.count(old), 1)
            elaborate(prefix.replace(old, old.replace("some (103)", "some (102)")), success=False)
            old = "candidate.logical.entries[3]? = some ((104), .integer (1))"
            self.assertIn(old, code)
            elaborate(code.replace(old, old.replace(".integer (1)", ".integer (0)")), success=False)
            empty = table([], [], [])
            # Replay a match and a context-only failure separately from their output decisions.
            sources = ["import Arrow"]
            for i, (data, status) in enumerate((
                (example(regroup=False, stale=False), 0), (example(stale=False), 1),
                (example(regroup=False), 1), ({"expected": empty, "candidate": empty}, 0),
            )):
                proof = invoke("--by-id", "--batches", "--emit-lean", text=json.dumps(data), status=status)
                sources.append(proof.removeprefix("import Arrow\n").replace("ArrowKeyedCase", f"BatchProof{i}"))
            elaborate("\n".join(sources))


if __name__ == "__main__":
    unittest.main()

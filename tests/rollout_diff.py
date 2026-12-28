#!/usr/bin/env python3
"""Exercise every global rollback subset and the independently bound proof table."""

import itertools
import json
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import pyarrow as pa
import pyarrow.parquet as pq

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import rollout, rollout_proof
from scripts.panel import Decisions, Track, check_panel


def fixture(path, data):
    names = [f"m{i}" for i in range(len(data[0][1]))]

    def column(values):
        return Decisions(pa.array(range(len(data))), pa.array(values))

    tracks = {
        name: Track(*(column([int(row[k][j]) for row in data]) for k in (1, 2)))
        for j, name in enumerate(names)
    }
    rows = check_panel(column([row[0] for row in data]), tracks)["lean"]["rows"]
    ordered = [{"variant": "opt", "models": names, "choices": 3, "sample_id": row["id"], **row} for row in rows]
    pq.write_table(pa.Table.from_pylist(ordered[::-1]), path, row_group_size=8)
    return ordered, names


def call(source, *args, status=0):
    proc = subprocess.run([
        sys.executable, ROOT / "scripts/rollout.py", source, "--variant", "opt", *args,
    ], text=True, capture_output=True, timeout=120, check=False)
    if proc.returncode != status:
        raise AssertionError((proc.returncode, proc.stderr[:360], proc.stdout[:95]))
    if status == 2:
        if proc.stdout:
            raise AssertionError("unexpected partial result")
        return proc.stderr
    return json.loads(proc.stdout)


class Rollout(unittest.TestCase):
    def test_nonmonotone(self):
        with TemporaryDirectory() as tmp:
            source = Path(tmp) / "matrix.parquet"
            target = Path(tmp) / "result"
            rows, names = fixture(source, [
                (0, "0111", "1111"), (0, "1101", "1111"), (0, "1110", "1111"),
                (0, "1102", "2111"), (0, "1111", "1111"), (0, "0111", "0000"),
                *([(0, "0000", "0000")] * 60),
            ])
            report = call(source, "--output", target, "--certify", "--check", "m0", status=1)
            self.assertEqual(report["policy_count"], 16)
            self.assertEqual(report["passing_slots"], [[0, 2, 3], [0, 1, 2, 3]])
            self.assertEqual(report["minimum_models"], [["m0", "m2", "m3"]])
            proof = report["certificate"]
            self.assertIn("RolloutCase.optimum", proof["roots"])
            self.assertIn("RolloutCase.affected", proof["roots"])
            self.assertTrue(proof["exported_rollout_table_checked"])
            plans = pq.read_table(target / "policies.parquet").to_pylist()
            self.assertEqual(plans[0]["affected_ids"], [0, 1, 2])
            self.assertEqual(plans[1]["affected_ids"], [1, 2, 3])
            self.assertEqual(plans[13]["changed_choices"], 1)  # Shared errors can vanish despite individual drift.
            for mask, entry in enumerate(plans):
                self.assertEqual(mask, entry["mask"])
                self.assertEqual(entry["restore"], [m for i, m in enumerate(names) if mask & 1 << i])
                self.assertEqual(entry["new_wrong"], len(entry["affected_ids"]))

            call(source, "--check", "m3", "m0", "m2")
            call(source, "--check", status=1)
            self.assertIn("distinct", call(source, "--check", "m0", "m0", status=2))
            self.assertIn("distinct", call(source, "--check", "absent", status=2))

            # Give the reader a valid proof, but a different ID table with
            # the same size, failed plans, minima and number of errors.
            expected = [(r["slots"], r["affected_ids"]) for r in plans]
            expected[1] = ([0], [0, 1, 2])
            forged = target / "forged"
            with (
                patch.object(rollout_proof, "render", return_value=(target / "proof/Proof.lean").read_bytes()),
                self.assertRaisesRegex(ValueError, "wrong rollback slots or affected IDs"),
            ):
                rollout_proof.certify(rows, names, expected, report["passing_slots"],
                                      report["minimum_slots"], forged)
            self.assertFalse(forged.exists())

    def test_tied_optima_and_empty_minimum(self):
        with TemporaryDirectory() as tmp:
            source = Path(tmp) / "matrix.parquet"
            fixture(source, [(0, "00", "11")])
            self.assertEqual(call(source, "--certify")["minimum_slots"], [[0], [1]])
            fixture(source, [(0, "11", "11"), (0, "22", "00")])
            self.assertEqual(call(source)["minimum_slots"], [[]])

    def test_all_three_model_answers(self):
        with TemporaryDirectory() as tmp:
            source = Path(tmp) / "matrix.parquet"
            data = [(r[0], r[1:4], r[4:]) for r in itertools.product(range(3), repeat=7)]
            rows, names = fixture(source, data)
            actual = rollout.evaluate(pq.read_table(source), rows, names)
            self.assertEqual(actual[0]["new_wrong"], 156)
            for answer in actual:
                expected = []
                mask = answer["mask"]
                for i, (gold, pre, post) in enumerate(data):
                    chosen = tuple(pre[j] if mask & (1 << j) else post[j] for j in range(3))
                    if any(gold != c and chosen == (c, c, c) != pre for c in range(3)):
                        expected.append(i)
                self.assertEqual(answer["affected_ids"], expected)
            for change in ({"sample_id": 1}, {"candidate": [0, 0, 3]}, {"models": ["m0"] * 3}):
                broken = pa.Table.from_pylist([{**rows[0], **change}, *rows[1:3]])
                with self.assertRaises(ValueError):
                    rollout.validate(broken)


if __name__ == "__main__":
    unittest.main()

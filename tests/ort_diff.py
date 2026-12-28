#!/usr/bin/env python3
"""Exercise the archived no-optimization, default and selective ORT captures."""

import json
import subprocess
import sys
import unittest
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory

import pyarrow as pa
import pyarrow.parquet as pq

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import ort_evidence as evidence

CERTIFY = "--certify" in sys.argv
if CERTIFY:
    sys.argv.remove("--certify")


def call(*args, status=0):
    proc = subprocess.run([sys.executable, ROOT / "scripts/ort_panel.py", *args],
                          text=True, capture_output=True, timeout=720, check=False)
    if proc.returncode != status:
        raise AssertionError((proc.returncode, proc.stderr[:400], proc.stdout[:95]))
    if status == 2:
        if proc.stdout:
            raise AssertionError("unexpected partial result")
        return proc.stderr
    return json.loads(proc.stdout)


class OptimizerPanel(unittest.TestCase):
    def test_captures(self):
        with TemporaryDirectory() as tmp:
            out = Path(tmp) / "audit"
            flags = ["--certify"] if CERTIFY else []
            result = call("--output", out, "--reject-new-wrong-consensus", "default", *flags, status=1)
            self.assertEqual((result["questions"], result["source_columns"]), (3548, 9))
            self.assertTrue(all(result["qwen_two_off_matches_reference"].values()))
            primary, partial, joint = [result["variants"][k] for k in ("default", "qwen-only", "joint")]
            self.assertEqual((primary["changed_choices"], primary["changed_questions"]), (3870, 2670))
            self.assertEqual([v["changed"] for v in primary["models"].values()], [1860, 0, 1024, 986])
            self.assertEqual(primary["new_wrong_consensus"], {"questions": 23, "first_id": 27})
            self.assertEqual((partial["changed_choices"], partial["changed_questions"]), (2010, 1713))
            self.assertEqual(partial["new_wrong_consensus"], {"questions": 11, "first_id": 746})
            self.assertEqual(partial["compared_with_default_errors"], {
                "remaining": 3, "removed": 20, "introduced": 8, "first_introduced": 746,
            })
            self.assertEqual((joint["changed_choices"], joint["changed_questions"]), (0, 0))
            self.assertEqual(joint["equivalent_policy_slots"], [0, 2, 3])
            summary = result["rollout"]
            self.assertEqual(summary["policy_count"], 16)
            self.assertEqual(summary["passing_slots"], [[0, 2, 3], [0, 1, 2, 3]])
            self.assertEqual(summary["minimum_models"], [["qwen", "he", "ibm"]])
            if CERTIFY:
                proof = summary["certificate"]
                self.assertTrue(proof["exported_rollout_table_checked"])
                self.assertTrue(proof["exported_replacement_checked"])
                self.assertEqual(proof["replacement_slot"], 0)
                self.assertIn("RolloutCase.measurement", proof["roots"])
                self.assertIn("RolloutCase.optimum", proof["roots"])
                self.assertEqual(len(proof["roots"]), 22)
            plans = pq.read_table(out / "rollout/policies.parquet").to_pylist()
            self.assertEqual([p["new_wrong"] for p in plans], [23, 11, 23, 11, 15, 6, 15, 6, 18, 9, 18, 9, 9, 0, 9, 0])
            self.assertEqual(set(plans[1]["affected_ids"]) & set(plans[0]["affected_ids"]), {860, 2676, 3529})
            self.assertEqual(len(set().union(*(p["affected_ids"] for p in plans))), 43)
            for slot, witness in ((0, 522), (2, 2676), (3, 860)):
                for plan in plans:
                    self.assertEqual(witness in plan["affected_ids"], slot not in plan["slots"])
            matrix = pq.read_table(out / "panel/questions.parquet")
            answers = [matrix["candidate"][3548*i + 746].as_py() for i in range(3)]
            self.assertEqual(answers, [[1, 3, 3, 3], [3, 3, 3, 3], [3, 3, 0, 1]])
            self.assertEqual(matrix["gold"][746].as_py(), 1)

            # Another worker schedule must give the same complete policy table.
            serial = Path(tmp) / "one"
            other = call("--jobs", "1", "--workers", "1", "--require-stable", "joint",
                         "--reject-new-wrong-consensus", "joint", "--output", serial)
            self.assertEqual(other["variants"], result["variants"])
            self.assertEqual(pq.read_table(serial / "rollout/policies.parquet").to_pylist(), plans)
            call("--reject-new-wrong-consensus", "qwen-only", status=1)

    def test_source_checks(self):
        data, record = evidence.load(evidence.EVIDENCE)
        for source, key, value in (
            ("qwen_two_off", "disabled", ["DivMulFusion"]),
            ("q3_default", "optimized", False),
            ("he_default", "prompts_sha256", "0"*64),
            ("ibm_default", "model_proto_sha256", "0"*64),
        ):
            altered = deepcopy(record["sources"])
            altered[source]["summary"][key] = value
            altered[source]["summary_sha256"] = evidence.digest(evidence.canonical(altered[source]["summary"]))
            with self.assertRaises(ValueError):
                evidence.validate(data, altered)
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            # The file checksum is updated, the original prediction digest is unchanged.
            damaged = data.set_column(data.schema.get_field_index("qwen_default"), "qwen_default", data["qwen_off"])
            pq.write_table(damaged, directory / "choices.parquet")
            record["choices_sha256"] = evidence.digest((directory / "choices.parquet").read_bytes())
            (directory / "manifest.json").write_bytes(evidence.canonical(record))
            self.assertIn("recorded predictions", call("--evidence", directory, status=2))

    def test_capture_rejects_inconsistent_winner_file(self):
        data, record = evidence.load(evidence.EVIDENCE)
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            folder = root / "qwen/stock"
            folder.mkdir(parents=True)
            column = evidence.project(data, "qwen_off")
            column = column.append_column("length", pa.array([1] * len(data)))
            column = column.append_column("last_sha256", pa.array(["0"*64] * len(data)))
            pq.write_table(column, folder / "decisions.parquet")
            scores = bytes(20 * len(data))
            info = record["sources"]["qwen_off"]["summary"]
            info["scores_sha256"] = evidence.digest(scores)
            (folder / "summary.json").write_bytes(evidence.canonical(info))
            (folder / "choices.f32").write_bytes(scores)
            (folder / "predicted.i32").write_bytes(evidence.predictions(data["qwen_default"].to_pylist()))
            with self.assertRaisesRegex(ValueError, "predictions"):
                evidence.capture((root, root, root), root / "invalid")


if __name__ == "__main__":
    unittest.main()

#!/usr/bin/env python3
"""Four independent model deliveries, two overlapping local row ranges."""

import hashlib
import itertools
import json
import random
import struct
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
from scripts import arc_records, certify_panel

MODELS = ["d", "z", "c", "a"]
# Gold, four baseline choices, four candidate choices.
CASES = [
    (0, "0000", "0000"), (1, "0000", "1111"), (0, "0000", "1100"), (0, "0012", "0000"),
    (2, "2230", "1312"), (2, "2022", "0222"), (1, "2200", "3032"), (0, "0123", "0123"),
]


def totals(rows):
    return {
        split: {"rows": len(group), "correct": sum(r["gold"] == r["prediction"] for r in group)}
        for split in ("ARC-Challenge", "ARC-Easy")
        if (group := [r for r in rows if r["split"] == split])
    }


def write(root):
    rng = random.Random(710)
    for (j, model), lane in itertools.product(enumerate(MODELS), ("recode", "raw", "stock")):
        rows = [{
            "sample_id": i, "split": "ARC-Challenge" if i < 4 else "ARC-Easy",
            "row": i % 4, "choices": 4, "gold": gold,
            "prediction": int((after if lane == "raw" else before)[j]),
        } for i, (gold, before, after) in enumerate(CASES)]
        choices = b"".join(struct.pack("<i", r["prediction"]) for r in rows)
        rng.shuffle(rows)
        folder = root / model / lane
        folder.mkdir(parents=True)
        pq.write_table(pa.Table.from_pylist(rows), folder / "decisions.parquet", row_group_size=5)
        (folder / "summary.json").write_text(json.dumps({
            "protocol": "plain-v1", "requests": len(rows), "stats": totals(rows), "optimized": False,
            "predicted_sha256": hashlib.sha256(choices).hexdigest(),
            "prompts_sha256": hashlib.sha256(model.encode()).hexdigest(),
            "tokenizer_sha256": hashlib.sha256(("tokens" + model).encode()).hexdigest(),
            "answer_ids": [j, j + 1, j + 2, j + 3, j + 4],
        }))


def write_records(root):
    # Synthetic report structure only. Score payloads are opaque to the Arrow consumer.
    def digest(raw):
        return hashlib.sha256(raw).hexdigest()

    manifest = {}
    n = 3548
    for j, model in enumerate(MODELS):
        block = b"".join(bytes([3, i % 4, j, (j + int(i % 4 == j)) % 4]) + bytes(40) for i in range(n))
        (root / f"{model}.bin").write_bytes(block)
        sections = {}
        for name, start, end in (("all", 0, n), ("easy", 1172, n), ("challenge", 0, 1172)):
            sections[name] = {
                "offset": start, "rows": end-start, "records_sha256": digest(block[start*44:end*44]),
                "changed_sha256": digest(b"".join(struct.pack("<I", i) for i in range(start, end) if i % 4 == j)),
                "proof": {"root": "ArcTrial.result", "exported_bytes_and_positions": True, "declarations": 1},
            }
        manifest[model] = sections
        runs = {}
        for lane, offset in (("recode", 2), ("raw", 3)):
            labels = block[offset::44]
            rows = [{"split": "ARC-Challenge" if i < 1172 else "ARC-Easy", "gold": i % 4,
                     "prediction": v} for i, v in enumerate(labels)]
            runs[lane] = {
                "answer_ids": [3, 4, 5, 6, 7], "tokenizer_sha256": digest(b"tokens"),
                "prompts_sha256": digest(b"fixture"), "protocol": "plain-v1", "requests": n,
                "extraction": {"widths_sha256": digest(bytes([4])*n)},
                "predicted_sha256": digest(struct.pack(f"<{n}i", *labels)),
                "stats": totals(rows), "optimized": False,
            }
        (root / f"{model}.json").write_text(json.dumps({
            "model": model, "protocol": "plain-v1", "runs": runs, "recode_vs_raw": sections,
            "corpus": {f"arc/{key}/test-00000-of-00001.parquet": {"sha256": val}
                       for key, val in arc_records.CORPUS.items()},
        }))
    (root / "proofs.json").write_text(json.dumps(manifest))


def call(root, *flags, status=0, subset=True):
    cmd = [sys.executable, ROOT / "scripts/arc_panel.py", root, "--models", *MODELS, "--batch-size", "3" if subset else "61"]
    if subset:
        cmd.append("--subset")
    result = subprocess.run([*cmd, *flags], capture_output=True, text=True, timeout=90, check=False)
    if result.returncode != status:
        raise AssertionError((result.returncode, result.stderr[:500], result.stdout[:300]))
    if status == 2:
        if result.stdout:
            raise AssertionError("expected no partial result")
        return result.stderr
    return json.loads(result.stdout)


class ArcPanel(unittest.TestCase):
    def test_parallel_and_serial(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            write(root)
            serial = call(root, "--jobs", "1", "--workers", "1", "--require-stable", "stock",
                          "--output", root / "serial")
            parallel = call(root, "--verify-runs", "--jobs", "3", "--workers", "3", "--require-stable", "raw",
                            "--output", root / "parallel", status=1)
            self.assertEqual(parallel["variants"], serial["variants"])
            self.assertEqual((parallel["row_only_join_pairs"], parallel["checked_decision_pairs"]), (16, 64))
            r = parallel["variants"]["raw"]
            self.assertEqual((r["stable"], r["mixed"], r["all_changed"], r["opposite"]), (2, 3, 3, 2))
            self.assertEqual(r["agreement"], {
                "same_choice": 1, "new_choice": 1, "split": 1, "converged": 1, "neither": 4,
            })
            self.assertEqual(r["examples"]["split"]["sample_id"], 2)
            self.assertEqual(r["examples"]["opposite"]["sample_id"], 4)
            self.assertFalse(parallel["variants"]["stock"]["examples"])
            self.assertTrue(any(v["offset_batches"] and v["moved_from_file"] for v in parallel["files"].values()))
            data = [pq.read_table(root / name / "questions.parquet") for name in ("serial", "parallel")]
            self.assertNotEqual(data[0]["baseline_worker_rows"].to_pylist(), data[1]["baseline_worker_rows"].to_pylist())
            self.assertTrue(data[0].drop(["baseline_worker_rows", "candidate_worker_rows"]).equals(
                data[1].drop(["baseline_worker_rows", "candidate_worker_rows"])))
            self.assertEqual(data[1]["events"][4].as_py(), ["loss", "loss", "replacement", "gain"])
            for row in data[1].to_pylist():
                self.assertEqual(row["models"], MODELS)
                self.assertEqual(row["baseline"], list(map(int, CASES[row["sample_id"]][1])))
                lane = 2 if row["variant"] == "raw" else 1
                self.assertEqual(row["candidate"], list(map(int, CASES[row["sample_id"]][lane])))
            self.assertEqual(sum(pq.read_table(root / "parallel/patterns.parquet")["questions"].to_pylist()), 16)
            self.assertIn("expected both full test splits", call(root, status=2, subset=False))

    def test_proof_and_counterexamples(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            write(root)
            dest = root / "evidence"
            result = call(root, "--variants", "raw", "--certify", "--output", dest)
            cert = result["variants"]["raw"]["certificate"]
            self.assertEqual(cert["counts"]["opposite"], 2)
            self.assertTrue(cert["exported_matrix_checked"])
            self.assertEqual(len(cert["roots"]), 5)
            self.assertIn("PanelCase.transitions", cert["roots"])
            original = pq.read_table(dest / "questions.parquet").to_pylist()

            # Swap in a valid proof for a different wrong answer. Every flag,
            # event, count, shape, ID and ordering still matches the source.
            alternate = [{**r, "baseline": list(r["baseline"])} for r in original]
            alternate[6]["baseline"][0] = 0
            with (
                patch.object(certify_panel, "render", return_value=certify_panel.render(alternate, 4)),
                self.assertRaisesRegex(ValueError, "exported decision differs"),
            ):
                certify_panel.certify(dest / "questions.parquet", "raw", root / "other-inputs")

            def rejected(rows, name):
                case = root / (name + ".parquet")
                pq.write_table(pa.Table.from_pylist(rows), case)
                proof = root / name
                proc = subprocess.run([
                    sys.executable, ROOT / "scripts/certify_panel.py", case, "--variant", "raw", "--output", proof,
                ], capture_output=True, text=True, timeout=90, check=False)
                self.assertEqual(proc.returncode, 2, proc.stderr[:400])
                self.assertIn("decide", proc.stderr)
                self.assertFalse(proof.exists())

            # Keep every aggregate count unchanged. Two individual claims are false.
            forged = [dict(r) for r in original]
            forged[0]["opposite"], forged[4]["opposite"] = True, False
            rejected(forged, "wrong_flags")
            forged = [{**r, "events": list(r["events"])} for r in original]
            forged[4]["events"][0] = "gain"
            rejected(forged, "wrong_event")
            # Each block is internally sorted but the boundary ID occurs twice.
            duplicate = [{**original[0], "sample_id": min(i, 63)} for i in range(65)]
            rejected(duplicate, "duplicate_boundary")

    def test_packed_projection(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_records(root)
            result = call(root, "--records", "--verify-runs", "--output", root / "result", subset=False)
            self.assertEqual(result["variants"]["raw"]["changed_models"], [0, 3548, 0, 0, 0])
            self.assertEqual(result["row_only_join_pairs"], 5892)
            for meta in result["record_files"].values():
                self.assertIn("proofs_sha256", meta)
                self.assertIn("source_report_sha256", meta)

            report = root / (MODELS[0] + ".json")
            obj = json.loads(report.read_text())
            obj["recode_vs_raw"]["easy"]["changed_sha256"] = obj["recode_vs_raw"]["all"]["changed_sha256"]
            report.write_text(json.dumps(obj))
            self.assertIn("for easy", call(root, "--records", "--verify-runs", subset=False, status=2))
            # Change a score byte only. The proof digest must still detect it.
            path = root / (MODELS[0] + ".bin")
            data = path.read_bytes()
            path.write_bytes(data[:-1] + b"X")
            self.assertIn("for easy", call(root, "--records", subset=False, status=2))
            path.write_bytes(data[:-1])
            self.assertIn("records of 44 bytes", call(root, "--records", subset=False, status=2))
            (root / "proofs.json").unlink()
            path.write_bytes(data[:2] + b"\x04" + data[3:])
            self.assertIn("invalid ARC", call(root, "--records", subset=False, status=2))

    def test_reject_inconsistent_metadata(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            write(root)
            path = root / MODELS[-1] / "raw/decisions.parquet"
            original = pq.read_table(path).to_pylist()
            changed = [{**original[0], "prediction": (original[0]["prediction"] + 1) % 4}, *original[1:]]
            pq.write_table(pa.Table.from_pylist(changed), path)
            self.assertIn("joined choices", call(root, "--verify-runs", status=2))
            pq.write_table(pa.Table.from_pylist(original), path)
            run = path.parent / "summary.json"
            data = json.loads(run.read_text())
            data["answer_ids"].reverse()
            run.write_text(json.dumps(data))
            self.assertIn("answer encoding", call(root, "--verify-runs", status=2))
            for change in (
                {"sample_id": original[1]["sample_id"]}, {"sample_id": 200}, {"prediction": 4},
                {"gold": (original[0]["gold"] + 1) % 4}, {"row": 3000}, {"split": "unknown"},
                {"choices": 5}, {"prediction": None},
            ):
                modified = [{**original[0], **change}, *original[1:]]
                pq.write_table(pa.Table.from_pylist(modified), path)
                self.assertIn("arc panel:", call(root, status=2))


if __name__ == "__main__":
    unittest.main()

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
from scripts.panel import Decisions, Track, check_panel
from scripts.replay import invoke, replay

MODELS = ["d", "z", "c", "a"]
# Gold, four baseline choices, four candidate choices.
CASES = [
    (0, "0000", "0000"), (1, "0000", "1111"), (0, "0000", "1100"), (0, "0012", "0000"),
    (2, "2230", "1312"), (2, "2022", "0222"), (1, "2200", "3032"), (0, "0123", "0123"),
]


def measured_pair(save):
    # Same integer buffers and sliced worker orders as examples/ArcAgreement.lean.
    mask = pa.py_buffer(bytes([6]))
    keys = pa.Array.from_buffers(pa.uint16(), 2, [mask, pa.py_buffer(struct.pack("<3H", 0, 232, 1836))], offset=1)

    def table(a, b):
        return Decisions(keys, pa.Array.from_buffers(pa.uint8(), 2, [mask, pa.py_buffer(bytes([255, a, b]))], offset=1))

    def reverse(data):
        def swap(xs):
            return pa.chunked_array([xs.slice(1, 1), xs.slice(0, 1)])
        return Decisions(swap(data.ids), swap(data.values))

    before, after = table(0, 0), table(1, 1)
    models = {"qwen": Track(before, reverse(after)), "q3": Track(reverse(before), after),
              "he": Track(reverse(before), reverse(after))}
    return check_panel(table(0, 1), models, save=save)


def totals(rows):
    return {
        split: {"rows": len(group), "correct": sum(r["gold"] == r["prediction"] for r in group)}
        for split in ("ARC-Challenge", "ARC-Easy")
        if (group := [r for r in rows if r["split"] == split])
    }


def write(root, cases=CASES):
    mid = len(cases) // 2
    rng = random.Random(710)
    for (j, model), lane in itertools.product(enumerate(MODELS), ("recode", "raw", "stock")):
        rows = [{
            "sample_id": i, "split": "ARC-Challenge" if i < mid else "ARC-Easy",
            "row": i if i < mid else i-mid, "choices": 4, "gold": gold,
            "prediction": int((after if lane == "raw" else before)[j]),
        } for i, (gold, before, after) in enumerate(cases)]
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


def call(root, *flags, status=0, subset=True, models=MODELS):
    cmd = [sys.executable, ROOT / "scripts/arc_panel.py", root, "--models", *models, "--batch-size", "3" if subset else "61"]
    if subset:
        cmd.append("--subset")
    result = subprocess.run([*cmd, *flags], capture_output=True, text=True, timeout=240, check=False)
    if result.returncode != status:
        raise AssertionError((result.returncode, result.stderr[:500], result.stdout[:300]))
    if status == 2:
        if result.stdout:
            raise AssertionError("expected no partial result")
        return result.stderr
    return json.loads(result.stdout)


class ArcPanel(unittest.TestCase):
    def test_measured_pair(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            saved = root / "observed.json"
            measured = measured_pair(saved)["lean"]
            self.assertEqual(json.loads(saved.read_bytes()), json.loads((ROOT / "examples/arc-agreement.json").read_bytes()))
            self.assertEqual([r["id"] for r in measured["rows"]], [232, 1836])
            self.assertEqual([r["events"] for r in measured["rows"]], [["loss"]*3, ["gain"]*3])
            self.assertEqual([r["baseline_rows"] for r in measured["rows"]], [[0, 1, 1], [1, 0, 0]])
            self.assertEqual([r["candidate_rows"] for r in measured["rows"]], [[1, 0, 1], [0, 1, 0]])
            self.assertEqual([r["agreement"] for r in measured["rows"]], ["new_choice"]*2)
            (root / "ArcAgreement.lean").write_bytes((ROOT / "examples/ArcAgreement.lean").read_bytes())
            invoke("lean", "-DwarningAsError=true", "-o", "ArcAgreement.olean", "ArcAgreement.lean", work=root)
            invoke("leanchecker", "ArcAgreement", work=root)
            names = ("physical", "assignment", "transitions", "unchanged_scores")
            replay("ArcAgreement", ["ArcAgreement." + name for name in names], root)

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
            patterns = pq.read_table(root / "parallel/patterns.parquet").to_pylist()
            self.assertEqual(sum(r["questions"] for r in patterns), 16)
            for group in patterns:
                ids = [r["sample_id"] for r in data[1].to_pylist()
                       if r["events"] == group["events"] and r["variant"] == group["variant"]]
                self.assertEqual(group["sample_ids"], ids)
                self.assertEqual(group["first_id"], ids[0])
                self.assertEqual(group["models"], MODELS)
            self.assertIn("expected both full test splits", call(root, status=2, subset=False))

    def test_every_transition_pattern(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            # Correct answer 0. Every joint transition occurs exactly once.
            votes = {"retained": (0, 0), "missed": (1, 1), "gain": (1, 0),
                     "loss": (0, 1), "replacement": (1, 2)}
            cases, expected = [], {}
            for i, events in enumerate(itertools.product(votes, repeat=4)):
                before, after = zip(*(votes[k] for k in events), strict=True)
                cases.append((0, before, after))
                expected[events] = [i]
            write(root, cases)
            dest = root / "result"
            result = call(root, "--variants", "raw", "--verify-runs", "--certify",
                          "--reject-new-wrong-consensus", "raw", "--output", dest, status=1)
            proof = result["variants"]["raw"]["certificate"]
            self.assertEqual(proof["distinct_patterns"], 5**4)
            # Any mixture of missed and loss containing at least one loss
            # converges to 1 or moves from 0 to 1. Four replacements move to 2.
            self.assertEqual(proof["new_wrong_consensus"], {"questions": 2**4, "first_id": 158})
            self.assertIn("PanelCase.riskAt", proof["roots"])
            self.assertIn("PanelCase.riskCount", proof["roots"])
            self.assertIn("PanelCase.riskByAgreement", proof["roots"])
            self.assertEqual(proof["counts"], {
                "stable": 2**4, "mixed": 5**4 - 2**4 - 3**4, "all_changed": 3**4,
                "opposite": 5**4 - 2*4**4 + 3**4, "same_choice": 2, "new_choice": 3,
                "split": 92, "converged": 28, "neither": 500,
            })
            groups = pq.read_table(dest / "patterns.parquet").to_pylist()
            self.assertEqual({tuple(r["events"]): r["sample_ids"] for r in groups}, expected)

    def test_consensus(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            cases = [
                (0, "1111", "1111"),  # same wrong answer
                (0, "0011", "0000"),  # correct convergence
                (0, "1212", "1122"),  # changed but still divided
                (0, "1111", "2222"),  # different wrong answer
                (0, "0111", "1111"),  # wrong convergence
                (0, "0000", "3333"),  # all newly wrong
            ]
            write(root, cases)
            dest = root / "evidence"
            report = call(root, "--reject-new-wrong-consensus", "raw", "stock", "--output", dest, status=1)
            self.assertEqual(report["variants"]["raw"]["new_wrong_consensus"], {"questions": 3, "first_id": 3})
            self.assertEqual(report["variants"]["stock"]["new_wrong_consensus"], {"questions": 0, "first_id": None})
            call(root, "--reject-new-wrong-consensus", "stock")
            self.assertIn("must name paths", call(root, "--reject-new-wrong-consensus", "absent", status=2))
            matrix = dest / "questions.parquet"
            proof = certify_panel.certify(matrix, "stock", root / "empty", consensus=True)
            self.assertEqual(proof["new_wrong_consensus"]["questions"], 0)
            # Keep the number of failures, replace a new one with an old one.
            with (
                patch.object(certify_panel, "wrong_ids", return_value=[0, 4, 5]),
                self.assertRaisesRegex(RuntimeError, "decide"),
            ):
                certify_panel.certify(matrix, "raw", root / "forged", consensus=True)

    def test_proof_and_counterexamples(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            write(root)
            dest = root / "evidence"
            result = call(root, "--variants", "raw", "--certify", "--output", dest)
            cert = result["variants"]["raw"]["certificate"]
            self.assertEqual(cert["counts"]["opposite"], 2)
            self.assertTrue(cert["exported_matrix_checked"])
            self.assertEqual(len(cert["roots"]), 7)
            self.assertIn("PanelCase.patternIds", cert["roots"])
            self.assertTrue(cert["exported_pattern_ids_checked"])
            self.assertEqual(cert["patterns_sha256"], hashlib.sha256((dest / "patterns.parquet").read_bytes()).hexdigest())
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

            # Exchange IDs between groups. All event counts are unchanged.
            groups = pq.read_table(dest / "patterns.parquet").to_pylist()
            a, b = [g for g in groups if len(g["sample_ids"]) == 1][:2]
            for field in ("sample_ids", "first_id"):
                a[field], b[field] = b[field], a[field]
            wrong = root / "wrong_groups.parquet"
            pq.write_table(pa.Table.from_pylist(groups), wrong)
            with self.assertRaisesRegex(ValueError, "wrong sample IDs"):
                certify_panel.certify(dest / "questions.parquet", "raw", root / "swapped", patterns=wrong)
            # Bypass the adapter check to test the concrete Lean theorem too.
            wrong_ids = [dict(r) for r in original]
            wrong_ids[0]["sample_id"], wrong_ids[4]["sample_id"] = 4, 0
            with (
                patch.object(certify_panel, "group_term", return_value=certify_panel.group_term(wrong_ids, 4)),
                self.assertRaisesRegex(RuntimeError, "decide"),
            ):
                certify_panel.certify(dest / "questions.parquet", "raw", root / "bad-proof")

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

            # Replay the new physical files as ordinary direct captures in file order.
            direct = call(root / "result/reconstructed", "--variants", "raw", "--workers", "1",
                          "--output", root / "direct", subset=False)
            self.assertEqual(direct["variants"], result["variants"])
            matrices = [pq.read_table(root / source / "questions.parquet") for source in ("result", "direct")]
            self.assertFalse(matrices[0].equals(matrices[1]))
            self.assertEqual(*(certify_panel.render(x.to_pylist(), len(MODELS)) for x in matrices))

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

    def test_historical_comparison(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            # Repeat one pattern across three independent block proofs.
            cases = [*CASES, (0, "1000", "2000"), (0, "1000", "3000"), *([CASES[0]]*119)]
            write(root, cases)
            choices = len(cases) * len(MODELS) * 2
            original = call(root, "--output", root / "reference")
            rows = pq.read_table(root / "reference/questions.parquet").to_pylist()[::-1]
            history = root / "reverse.parquet"

            def compare(data, status, *flags):
                pq.write_table(pa.Table.from_pylist(data), history, row_group_size=3)
                return call(root, "--workers", "1", "--against", history, *flags, status=status, models=MODELS[::-1])

            current = compare(rows, 0, "--output", root / "match")
            self.assertEqual(len(pq.read_table(root / "match/differences.parquet")), 0)
            self.assertEqual(current["against"]["take"], [3, 2, 1, 0])
            for lane in ("raw", "stock"):
                self.assertEqual(current["against"]["variants"][lane], {
                    "checked_choices": choices, "different_choices": 0, "different_questions": 0, "first": None,
                })
                # Reordering models preserves the per-question joint outcomes.
                self.assertEqual(original["variants"][lane]["agreement"], current["variants"][lane]["agreement"])
                self.assertEqual(original["variants"][lane]["changed_models"], current["variants"][lane]["changed_models"])

            # A different wrong answer preserves the transition, group and score.
            altered = [{**r, "baseline": list(r["baseline"])} for r in rows]
            event = next(r for r in altered if r["variant"] == "raw" and r["sample_id"] == 6)
            event["baseline"][0] = 0
            observed = compare(altered, 1)["against"]["variants"]
            self.assertEqual(observed["raw"], {
                "checked_choices": choices, "different_choices": 1, "different_questions": 1,
                "first": {"sample_id": 6, "model": MODELS[0], "side": "baseline"},
            })
            self.assertEqual(observed["stock"]["different_choices"], 0)
            # Adjacent mistakes trade wrong answers. Even the individual
            # transition membership and the model's choice histogram agree.
            swapped = [{**r, "candidate": list(r["candidate"])} for r in rows]
            a, b = [r for r in swapped if r["variant"] == "raw" and r["sample_id"] in (8, 9)]
            self.assertEqual(a["events"], b["events"])
            a["candidate"][0], b["candidate"][0] = b["candidate"][0], a["candidate"][0]
            out = root / "drift"
            report = compare(swapped, 1, "--output", out, "--variants", "raw", "--certify")
            report["variants"]["raw"].pop("certificate")
            self.assertEqual(report["variants"]["raw"], current["variants"]["raw"])
            changes = out / "differences.parquet"
            differences = pq.read_table(changes).to_pylist()
            self.assertEqual(differences, [
                {"variant": "raw", "sample_id": i, "model": MODELS[0], "side": "candidate",
                 "prior": a, "current": b} for i, a, b in [(8, 3, 2), (9, 2, 3)]
            ])
            historical = report["against"]["variants"]["raw"]
            proof = historical.pop("certificate")
            self.assertEqual(historical, {
                "checked_choices": choices, "different_choices": 2, "different_questions": 2,
                "first": {"sample_id": 8, "model": MODELS[0], "side": "candidate"},
            })
            self.assertEqual(proof["different_choices"], 2)
            self.assertEqual(proof["counts"]["stable"], len(cases) - 2)
            self.assertEqual(proof["differences_sha256"], hashlib.sha256(changes.read_bytes()).hexdigest())
            self.assertEqual(proof["models"][-2:], ["d/baseline", "d/candidate"])
            self.assertIn("PanelCase.changeAt", proof["roots"])
            self.assertIn("PanelCase.differentChoices", proof["roots"])
            self.assertTrue((out / "history-proof-raw/Proof.lean").is_file())

            # The same number of changes on the same row IDs with a
            # different model or direction must not pass the replay.
            for change in ({"model": "a"}, {"side": "baseline"}, {"prior": 0}):
                altered = [{**differences[0], **change}, differences[1]]
                pq.write_table(pa.Table.from_pylist(altered), changes)
                with self.assertRaisesRegex(ValueError, "individual historical choices"):
                    certify_panel.certify(out / "history.parquet", "raw", root / "wrong", differences=changes)
            with self.assertRaisesRegex(ValueError, "paired"):
                certify_panel.check_differences(changes, "raw", ["d/candidate", "d/baseline"], [])
            renamed = [{**r, "models": MODELS[::-1]} for r in rows]
            self.assertGreater(compare(renamed, 1)["against"]["variants"]["raw"]["different_questions"], 0)
            for change in ({"gold": 2}, {"models": ["a"]*4}, {"baseline": []}, {"candidate": [1, 2, 3, 4]}):
                self.assertIn("arc panel:", compare([{**rows[0], **change}, *rows[1:]], 2))
            self.assertIn("duplicate ID", compare([rows[1], *rows[1:]], 2))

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

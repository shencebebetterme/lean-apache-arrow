#!/usr/bin/env python3
"""Identity-preserving alignment, independent chunking and proof perturbations."""

import hashlib
import itertools
import json
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from test_certificates import elaborate
from test_cli import ROOT, batch, fixture, invoke

sys.path.insert(0, str(ROOT))
from scripts.certify import generate


def vector(xs, width=1, *, signed=True, skip=0):
    padded = [0] * skip + list(xs)
    valid = sum((x is not None) << i for i, x in enumerate(padded))
    return {
        "type": ("" if signed else "u") + f"int{width * 8}",
        "offset": skip, "length": len(xs),
        "validity": valid.to_bytes((len(padded) + 7) // 8, "little").hex(),
        "data": b"".join((x or 0).to_bytes(width, "little", signed=signed) for x in padded).hex(),
    }


def table(ids, values):
    return {"ids": {"column": vector(ids)}, "values": {"column": vector(values)}}


def run(data, *args, status=0):
    return json.loads(invoke("--by-id", *args, text=json.dumps(data), status=status))


class Keyed(unittest.TestCase):
    def test_identical_positional_values_are_insufficient(self):
        good = json.loads(invoke("--by-id", fixture("keyed-shuffled")))
        self.assertEqual(good["moved_count"], 4)
        self.assertTrue(good["matches"])
        self.assertNotIn("take_indices", good)
        take = json.loads(invoke("--by-id", "--take-indices", fixture("keyed-shuffled")))
        self.assertEqual(take["take_indices"], [3, 2, 0, 1])
        raw = json.loads(fixture("keyed-stale").read_text())
        self.assertEqual(raw["expected"]["values"], raw["candidate"]["values"])
        for limit in (0, 1, 2, 3, 99):
            report = run(raw, "--diff-limit", str(limit), "--trace", status=1)
            self.assertEqual(report["diff"], {
                "expected_length": 4, "actual_length": 4,
                "mismatch_count": 3, "rows": [0, 1, 2][:limit],
            })
            err = report["error"]
            self.assertEqual((err["row"], err["candidate_row"], err["id"]), (0, 3, 1003))
            self.assertEqual((err["expected"]["value"], err["actual"]["value"]), (0, 1))
        for flags in ([], ["--summary"], ["--trace", "--summary"]):
            err = run(raw, *flags, status=1)["error"]
            self.assertNotIn("id", err)
            self.assertNotIn("value", err["actual"])
            self.assertNotIn("value", err["expected"])

    def test_rejects_bad_identity(self):
        base = table([4, 2, 5], [0, None, 1])
        for side in ("expected", "candidate"):
            for ids, values, problem in (
                ([4, 2], [0, None, 1], {"code": "column_length", "id_length": 2, "value_length": 3}),
                ([4, None, 5], [0, 0, 0], {"code": "null_id", "row": 1}),
                ([5, 4, 5], [0, 0, 0], {"code": "duplicate_id", "first_row": 0, "row": 2}),
            ):
                record = {"expected": base, "candidate": base, side: table(ids, values)}
                result = run(record, "--take-indices", status=2)
                self.assertNotIn("take_indices", result)
                self.assertNotIn("matches", result)
                self.assertNotIn("diff", result)
                self.assertEqual({k: result["error"][k] for k in problem}, problem)
                self.assertEqual(result["error"]["side"], side)
                self.assertEqual(invoke("--by-id", "--emit-lean", text=json.dumps(record), status=2), "")
        for ids, code, side, row in (
            ([5, 4], "missing_id", "expected", 1),
            ([4, 2], "missing_id", "expected", 2),
            ([5, -1, 4], "unexpected_id", "candidate", 1),
            ([2, 5, 44, 4], "unexpected_id", "candidate", 2),
        ):
            record = {"expected": base, "candidate": table(ids, [None] * len(ids))}
            err = run(record, status=2)["error"]
            self.assertEqual((err["code"], err["side"], err["row"]), (code, side, row))

    def test_layout_validation_precedes_comparison(self):
        empty = {"ids": {"chunks": []}, "values": {"chunks": []}}
        self.assertTrue(run({"expected": empty, "candidate": table([], [])})["matches"])
        base = table([3], [1])
        boolean = {"column": {"type": "bool", "length": 1, "data": "01"}}
        for target in (
            {**base, "ids": boolean}, {**base, "values": boolean},
            {**base, "extra": []}, {**base, "ids": {**base["ids"], "slices": []}},
            {**base, "ids": {"chunks": [vector([3]), vector([], 2)]}},
            {**base, "ids": {"column": {"type": "int64", "length": 1, "data": "03"}}},
        ):
            report = run({"expected": base, "candidate": target}, status=2)
            self.assertFalse(report["ok"])
            self.assertNotIn("diff", report)
        for text in ("{}", '{"expected": {}, "expected": {}}', fixture("binary").read_text()):
            self.assertFalse(json.loads(invoke("--by-id", text=text, status=2))["ok"])
        self.assertEqual(invoke("--by-id", "--by-id", status=2), "")
        self.assertEqual(invoke("--take-indices", status=2), "")
        self.assertEqual(invoke("--by-id", "--take-indices", "--take-indices", status=2), "")
        self.assertEqual(invoke("--by-id", "--take-indices", "--emit-lean", status=2), "")

    def test_all_permutations_including_masked_and_extreme_integers(self):
        ids = [-2**63, 2**63-1, -1, 0, 1]
        values = [-128, 127, None, 0, 0]
        base = {"ids": {"column": vector(ids, 8, skip=7)}, "values": {"column": vector(values)}}
        records, expected = [], []
        for order in itertools.permutations(range(len(ids))):
            keys = [ids[i] for i in order]
            for changed in ([], [0, 2, 3]):
                result = [values[i] if i not in changed else 2345 for i in order]
                target = {
                    "ids": {"chunks": [vector(keys[:1], 8), vector([], 8), vector(keys[1:], 8, skip=9)]},
                    "values": {"chunks": [vector(result[:3], 4, skip=1), vector(result[3:], 4)]},
                }
                records.append({"expected": base, "candidate": target})
                expected.append((order, changed))
        reports = batch(records, "--by-id", "--trace", "--take-indices")
        for report, (order, changed) in zip(reports, expected, strict=True):
            self.assertEqual(report["moved_count"], sum(i != j for i, j in enumerate(order)))
            self.assertEqual(report["diff"]["rows"], changed)
            self.assertEqual(report["take_indices"], [order.index(i) for i in range(len(order))])
            if changed:
                err = report["error"]
                self.assertEqual((err["id"], err["candidate_row"]), (ids[0], order.index(0)))
            else:
                self.assertTrue(report["ok"])
        # A uint64 ID must keep every bit. A sign-changing value conversion
        # is a prediction mismatch even when raw bytes happen to match.
        ids64 = {"column": vector([2**64 - 1], 8, signed=False)}
        record = {"expected": {"ids": ids64, "values": {"column": vector([-1])}},
                  "candidate": {"ids": ids64, "values": {"column": vector([255], signed=False)}}}
        self.assertEqual(run(record, "--trace", status=1)["error"]["id"], 2**64 - 1)

    def test_certificate_payload_layouts(self):
        sources = ["import Arrow"]
        columns = [json.loads(fixture(name).read_text())["column"]
                   for name in ("binary", "nested", "dictionary")]
        columns.extend((
            {"type": "bool", "length": 3, "data": "05"},
            vector([None, -2**63, 2**63-1], 8, skip=7), vector([2**64-1], 8, signed=False),
            vector([]),
        ))
        for i, col in enumerate(columns):
            data = {"ids": {"column": vector(range(col["length"]))}, "values": {"column": col}}
            raw = json.dumps({"expected": data, "candidate": data})
            proof = invoke("--by-id", "--emit-lean", text=raw)
            bound, _, order = generate(raw.encode(), by_id=True)
            self.assertTrue(bound.startswith(proof.encode()))
            self.assertEqual(order, list(range(col["length"])))
            sources.append(proof.removeprefix("import Arrow\n").replace("ArrowKeyedCase", f"Payload{i}"))
        elaborate("\n".join(sources))

    def test_certificate_and_negative_controls(self):
        with TemporaryDirectory() as tmp:
            for name, rows in (("keyed-shuffled", []), ("keyed-stale", [0, 1, 2])):
                output = Path(tmp) / name
                result = subprocess.run(
                    [sys.executable, ROOT / "scripts/certify.py", "--by-id", fixture(name), "--output", output],
                    cwd=tmp, capture_output=True, check=False, timeout=180,
                )
                self.assertEqual(result.returncode, int(bool(rows)), result.stderr[:600])
                report = json.loads(result.stdout)
                self.assertEqual(report, json.loads((output / "report.json").read_bytes()))
                self.assertEqual(report["diff"]["rows"], rows)
                self.assertEqual(report["moved_count"], 4)
                self.assertEqual(report["matches"], not rows)
                self.assertEqual((output / "snapshot.json").read_bytes(), fixture(name).read_bytes())
                self.assertEqual(report["snapshot_sha256"], hashlib.sha256(fixture(name).read_bytes()).hexdigest())
                self.assertIn("ArrowKeyedCase.alignment", report["roots"])
                self.assertIn("ArrowKeyedCase.positions", report["roots"])
                self.assertGreaterEqual(report["declarations"], len(report["roots"]))
                self.assertEqual(output.stat().st_mode & 0o077, 0)
                if rows:
                    source = (output / "Proof.lean").read_text()
                    prefix = source.split("theorem result")[0] + "end ArrowKeyedCase\n"
                    # Falsify a local ID decoding even though the raw bytes stay unchanged.
                    local = prefix.split("def sourceIds :")[0] + "end ArrowKeyedCase\n"
                    elaborate(local.replace(".integer (1003)", ".integer (1005)", 1), success=False)
                    # Keep a sorted key and its value but forge its original row.
                    order = prefix.split("def candidateRows0")[0] + "end ArrowKeyedCase\n"
                    entry = "((1003, .integer (0)), 0)"
                    self.assertIn(entry, order)
                    elaborate(order.replace(entry, "((1003, .integer (0)), 3)"), success=False)
                    for forged in ("⟨4, [0, 2]⟩", "⟨3, [0, 1, 2]⟩"):
                        elaborate(prefix.replace("⟨4, [0, 1, 2]⟩", forged), success=False)
                    # A different permutation also moves all four IDs.
                    self.assertIn("def takeIndices : List Nat := [3, 2, 0, 1]", prefix)
                    elaborate(prefix.replace("[3, 2, 0, 1]", "[1, 0, 3, 2]"), success=False)

    def test_bound_proof_cli(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            src, proof, marker = [root / name for name in ("input.json", "Test.lean", "ran")]

            def run_cli(*args, code):
                result = subprocess.run(
                    [sys.executable, ROOT / "scripts/verify_keyed.py", *args, src, proof],
                    cwd=root, capture_output=True, check=False, timeout=180,
                )
                self.assertEqual(result.returncode, code, result.stderr[:500])
                if code == 2:
                    self.assertIn(b"certificate mismatch", result.stderr)
                else:
                    report = json.loads(result.stdout)
                    self.assertTrue(report["verified"])
                    self.assertEqual(report["matches"], code == 0)
                    self.assertIn("ArrowKeyedCase.uniqueTake", report["roots"])
                    self.assertEqual(report["snapshot_sha256"], hashlib.sha256(src.read_bytes()).hexdigest())

            data = fixture("keyed-shuffled").read_bytes()
            src.write_bytes(data)
            run_cli("--emit", code=0)
            self.assertEqual(proof.stat().st_mode & 0o077, 0)
            run_cli(code=0)
            for other in (data + b"\n", data.replace(b"00010701", b"0001ff01"), fixture("keyed-stale").read_bytes()):
                src.write_bytes(other)
                run_cli(code=2)
            src.write_bytes(data)
            proof.write_bytes(proof.read_bytes() + f'\n#eval IO.FS.writeFile "{marker}" "oops"\n'.encode())
            run_cli(code=2)
            self.assertFalse(marker.exists())
            proof = root / "Stale.lean"
            src.write_bytes(fixture("keyed-stale").read_bytes())
            run_cli("--emit", code=1)
            run_cli(code=1)


if __name__ == "__main__":
    unittest.main()

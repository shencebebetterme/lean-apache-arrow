#!/usr/bin/env python3
"""Offline certificate protocol, independent interventions and malformed inputs."""

import hashlib
import itertools
import json
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import nested

NAMES = ("safe", "alt", "local")


def path(name):
    return ROOT / "examples" / f"nested-{name}.json"


def fixture():
    return json.loads(path("safe").read_bytes())


def encode(data):
    return json.dumps(data, separators=(",", ":")).encode()


def replace_byte(view, key, pos, value):
    data = bytearray.fromhex(view[key])
    data[pos] = value
    view[key] = data.hex()


def cli(cwd, *args, status=0):
    run = subprocess.run(
        [sys.executable, "-S", ROOT / "scripts/nested.py", *args],
        cwd=cwd,
        capture_output=True,
        timeout=180,
        check=False,
    )
    if run.returncode != status:
        raise AssertionError((run.returncode, run.stderr[:800], run.stdout[:800]))
    return json.loads(run.stderr if status == 2 else run.stdout)


class NestedTests(unittest.TestCase):
    def test_three_certificates(self):
        with TemporaryDirectory() as tmp:
            directory = Path(tmp)
            proofs = {name: directory / f"Proof {name}.lean" for name in NAMES}
            for name, proof in proofs.items():
                status = int(name == "local")
                source = path(name)
                raw = source.read_bytes()
                issued = cli(directory, source, "--write", proof, status=status)
                self.assertTrue(issued["verified"])
                self.assertEqual(issued["accepted"], status == 0)
                self.assertEqual(issued["groups"], 7)
                self.assertEqual(issued["rows"], 21)
                self.assertEqual(issued["nullFlags"], 5)
                self.assertEqual(issued["maskErrors"], [])
                self.assertEqual(issued["selected"], [12, 15] if name == "alt" else [3, 9, 10, 16])
                self.assertEqual(issued["children"], 5 if name == "alt" else 8)
                self.assertEqual(issued["payloadErrors"], [])
                self.assertEqual(issued["ownerErrors"], [4, 5, 6, 7] if status else [])
                if status:
                    self.assertEqual(issued["error"], "child_owner")
                    self.assertEqual(
                        issued["firstOwner"], {"index": 4, "expected": [16, 5, 1, 0], "actual": [3, 1, 1, 0]}
                    )
                    self.assertEqual(cli(directory, source, status=1), issued)
                    self.assertIn("¬Arrow.Nested.Writeback sample", proof.read_text())
                else:
                    self.assertIn("Arrow.Nested.sound checked", proof.read_text())
                original = proof.read_bytes()
                self.assertEqual(proof.stat().st_mode & 0o077, 0)
                self.assertIn(hashlib.sha256(raw).hexdigest().encode(), original)
                moved = directory / "moved 输入.json"
                moved.write_bytes(raw)
                self.assertEqual(cli(directory, moved, "--verify", proof, status=status), issued)
                moved.write_bytes(raw + b"\n")
                other = directory / f"other-{name}.lean"
                self.assertEqual(cli(directory, moved, "--write", other, status=status), issued)
                self.assertNotEqual(other.read_bytes(), original)
                for record, stale in [(source, other), (moved, proof)]:
                    error = cli(directory, record, "--verify", stale, status=2)
                    self.assertIn("certificate mismatch", error["error"])
                self.assertEqual(proof.read_bytes(), original)
            for source, other in itertools.permutations(NAMES, 2):
                error = cli(directory, path(source), "--verify", proofs[other], status=2)
                self.assertIn("certificate mismatch", error["error"])
            old = proofs["safe"].read_bytes()
            cli(directory, path("safe"), "--write", proofs["safe"], status=2)
            self.assertEqual(proofs["safe"].read_bytes(), old)

    def test_never_execute_supplied_text(self):
        raw = path("local").read_bytes()
        proof, _ = nested.generate(raw)
        with patch.object(nested.subprocess, "run") as compiler:
            for candidate in (proof[:-1], proof + b'\n#eval IO.println "not trusted"\n', b""):
                with self.assertRaisesRegex(ValueError, "certificate mismatch"):
                    nested.verify(raw, candidate)
            compiler.assert_not_called()

    def test_visibility_and_coordinates(self):
        safe = fixture()
        bad = json.loads(path("local").read_bytes())
        self.assertEqual({k for k in safe if safe[k] != bad[k]}, {"owners"})
        self.assertEqual(safe["flat"], bad["flat"])
        self.assertEqual(safe["lists"][0]["offset"], 7)
        self.assertEqual(safe["lists"][0]["child"]["offset"], 2)
        self.assertEqual(safe["lists"][0]["child"]["fieldOffset"], 5)

        # Row 9 hides one physical child. Null structs hide a present v=311.
        # Output byte 15 lies past the first view. A null Boolean hides bit 10.
        hidden = fixture()
        replace_byte(hidden["lists"][2]["child"], "data", 32, 18)
        replace_byte(hidden["flat"][0], "data", 2, 0)
        replace_byte(hidden["flat"][0], "data", 15, 0)
        replace_byte(hidden["mask"][0], "bits", 1, 0xC5)
        self.assertTrue(nested.verify(encode(hidden))[1]["accepted"])

        # Null lists become empty without changing the flattened stream.
        empty = fixture()
        empty["filtered"][1]["valid"] = "0f"
        report = nested.verify(encode(empty))[1]
        self.assertEqual((report["error"], report["nestedErrors"]), ("filtered_payload", [1]))
        self.assertEqual((report["payloadErrors"], report["ownerErrors"]), ([], []))

        group = fixture()
        group["groups"][0].append(group["groups"][1].pop(0))
        report = nested.verify(encode(group))[1]
        self.assertEqual(report["error"], "filtered_identity")
        self.assertEqual((report["selectedErrors"], report["ownerErrors"]), ([0], [0, 1, 2, 3]))
        self.assertEqual((report["maskErrors"], report["payloadErrors"]), ([], []))

        field = fixture()
        field["flat"][0]["fieldValid"] = "bf"
        report = nested.verify(encode(field))[1]
        self.assertEqual((report["error"], report["payloadErrors"]), ("child_payload", [2]))

        masked = fixture()
        replace_byte(masked["mask"][0], "valid", 1, 0xC7)
        report = nested.verify(encode(masked))[1]
        self.assertEqual((report["error"], report["maskErrors"]), ("filter_mask", [5]))
        self.assertEqual((report["ownerErrors"], report["payloadErrors"]), ([], []))

        short = fixture()
        short["owners"].pop()
        short["flat"][-1]["length"] -= 1
        report = nested.verify(encode(short))[1]
        self.assertEqual(report["firstOwner"], {"index": 7, "expected": [16, 5, 1, 3], "actual": None})
        self.assertEqual(report["payloadErrors"], [7])

    def test_all_four_coordinates(self):
        for i, j in itertools.product(range(8), range(4)):
            changed = fixture()
            changed["owners"][i][j] += 1
            _, result = nested.generate(encode(changed))
            self.assertEqual((result["ownerErrors"], result["payloadErrors"]), ([i], []))
        self.assertEqual(nested.verify(encode(changed))[1]["error"], "child_owner")

    def test_typed_control(self):
        # Compile only the issuer's output and our own fixed test declarations.
        proof = nested.generate(path("safe").read_bytes())[0]
        control = (ROOT / "tests/NestedControl.lean.in").read_bytes()
        proc = subprocess.run(
            ["lake", "env", "lean", "--trust=0", "-s64000", "-DwarningAsError=true", "--stdin"],
            input=proof + control,
            cwd=ROOT,
            check=False,
            capture_output=True,
            timeout=120,
        )
        self.assertEqual(proc.returncode, 0, (proc.stdout + proc.stderr).decode()[:1000])

    def test_reject_invalid_inputs(self):
        raw = encode(fixture())
        invalid = [
            raw.replace(b'"format":', b'"format":0,"format":'),
            raw.replace(b'"fieldOffset":', b'"fieldOffset":3,"fieldOffset":', 1),
            raw.replace(b'"offset":7', b'"offset":7.0'),
            raw.replace(b'"offset":7', b'"offset":7e0'),
            raw.replace(b'"offset":7', b'"offset":true'),
            raw.replace(b'"offset":7', b'"offset":-1'),
            raw.replace(b'"offset":7', b'"offset":NaN'),
            raw.replace(b'"offset":7', b'"offset":null'),
            raw.replace(b'"valid":"ff0f"', b'"valid":"ff"'),
            raw.replace(b'"valid":"ff0f"', b'"valid":"ff0"'),
            raw.replace(b'"valid":"ff0f"', b'"valid":"ff00#eval"'),
            raw.replace(b'"beforeUs"', b'"unexpected"'),
            raw.replace(b'"fieldOffset":5', b'"fieldOffset":1'),
            raw.replace(b'"atUs":3600000000', b'"atUs":86400000000'),
            raw.replace(b'"bits":"00c12004"', b'"bits":null'),
            raw.replace(b'"data":"190037010000e7ff"', b'"data":"1900"'),
            raw.replace(b'"offsets":"00000000', b'"offsets":"'),
            raw + b" " * nested.MAX_RECORD,
            b"[]",
            b"\xff",
        ]
        for op in (
            lambda x: x["owners"].pop(),
            lambda x: x["selected"][0].append(None),
            lambda x: x["groups"][2].pop(),
            lambda x: x["lists"].extend([x["lists"][0]] * 25),
            lambda x: x["source"].update(sha256="9" * 63 + '"'),
            lambda x: x["query"].update(beforeUs=2**63),
            lambda x: x["flat"][0].update(data="00" * nested.MAX_BUFFER_BYTES),
            # Negative, descending and past-end offsets under a null list.
            lambda x: replace_byte(x["lists"][2], "offsets", 35, 0x80),
            lambda x: replace_byte(x["lists"][2], "offsets", 32, 3),
            lambda x: replace_byte(x["lists"][2], "offsets", 56, 19),
        ):
            doc = fixture()
            op(doc)
            invalid.append(encode(doc))
        with patch.object(nested.subprocess, "run") as compiler:
            for index, data in enumerate(invalid):
                with self.subTest(index=index), self.assertRaises(ValueError):
                    nested.verify(data)
            compiler.assert_not_called()


if __name__ == "__main__":
    unittest.main()

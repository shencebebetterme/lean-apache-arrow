#!/usr/bin/env python3
"""Check generated Lean terms, independent replay, invalid inputs and false reports."""
import hashlib
import json
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from test_cli import ROOT, binary, fixture, invoke


def certified(snapshot, output, status):
    proc = subprocess.run(
        [sys.executable, ROOT / "scripts/certify.py", snapshot, "--output", output],
        cwd=output.parent, capture_output=True, timeout=180, check=False,
    )
    if proc.returncode != status:
        raise AssertionError((proc.returncode, proc.stderr[:500], proc.stdout[:500]))
    return proc.stdout


def elaborate(text, success=True):
    with TemporaryDirectory() as tmp:
        src = Path(tmp) / "Test.lean"
        src.write_text(text, encoding="utf-8")
        result = subprocess.run(
            ["lake", "env", "lean", "-DwarningAsError=true", src],
            cwd=ROOT, capture_output=True, timeout=180, text=True, check=False,
        )
    out = result.stdout + result.stderr
    if result.returncode != int(not success) or "sorryAx" in out:
        raise AssertionError(out[:1500])
    if not success and ("decide" not in out or "is false" not in out or "error" not in out):
        raise AssertionError(f"unexpected reason for rejection: {out[:500]}")


class Certificates(unittest.TestCase):
    def test_physical_literals(self):
        large = binary([0, 1, 2], width=8)
        cases = [
            ({"chunks": [], "candidate": {"chunks": []}}, []),
            (json.loads(fixture("matching-mask").read_text()), []),
            (json.loads(fixture("wrong-mask").read_text()), [1]),
            (json.loads(fixture("reordered").read_text()), [1, 2, 4]),
        ]
        columns = [
            json.loads(fixture("nested").read_text())["column"],
            {"type": "bool", "validity": "7f03", "offset": 7, "length": 3, "data": "1203"},
            {"type": "large_list", "length": 1, "offsets": "00"*8 + "02" + "00"*7, "child": large},
        ]
        for width in (1, 2, 4, 8):
            for prefix in ("int", "uint"):
                columns.append({"type": prefix+str(8*width), "data": "ff"*width, "length": 1})
            columns.append({
                "type": "dictionary", "index_type": "int"+str(8*width), "offset": 1, "length": 2,
                "validity": "02", "data": "00"*width + "01" + "00"*(width-1) + "ff"*width,
                "dictionary": large,
            })
        for col in columns:
            cases.append(({"column": col, "candidate": {"chunks": [col]}}, []))
        modules = ["import Arrow"]
        for i, (snapshot, rows) in enumerate(cases):
            code = invoke("--emit-lean", "-", text=json.dumps(snapshot), status=int(bool(rows)))
            self.assertIn(f"source.changedRows steps candidate = {rows} :=", code)
            self.assertTrue(code.startswith("import Arrow\n"))
            # Check all generated syntax at once without declaring duplicate names.
            modules.append(code.removeprefix("import Arrow\n").replace("ArrowCase", f"Sample{i}"))
        elaborate("\n".join(modules))

    def test_cli_refuses_invalid_proofs(self):
        raw = fixture("matching-mask").read_text()
        for args in (["--jsonl"], ["--trace"], ["--summary"], ["--diff-limit", "0"], ["--emit-lean"]):
            self.assertEqual(invoke("--emit-lean", *args, text=raw, status=2), "")
        invalid = json.loads(fixture("descending").read_text())
        invalid["candidate"] = {"chunks": []}
        incompatible = json.loads(raw)
        incompatible["candidate"] = {"column": {"type": "bool", "data": "07", "length": 3}}
        for text in (fixture("binary").read_text(), json.dumps(invalid), json.dumps(incompatible),
                     '{"chunks":[],"chunks":[],"candidate":{"chunks":[]}}',
                     raw.replace('"41"', '"41\\nend ArrowCase"')):
            self.assertEqual(invoke("--emit-lean", text=text, status=2), "")

    def test_rechunked_dense_bytes(self):
        def split(values, size):
            return [{"type": "int8", "length": len(values[k:k+size]), "data": values[k:k+size].hex()}
                    for k in range(0, len(values), size)]

        n = 1797
        data = bytes(k % 256 for k in range(n+9))
        other = bytearray(data[7:7+n])
        changes = [0, 119, 120, 121, 255, 256, 1796]
        for i in changes:
            other[i] ^= 128
        case = {"chunks": split(data, 127), "slices": [[7, n]], "candidate": {"chunks": split(other, 256)}}
        code = invoke("--emit-lean", text=json.dumps(case), status=1)
        self.assertIn(f"source.changedRows steps candidate = {changes} :=", code)
        elaborate(code)

    def test_replay_and_negative_control(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp) / "checked 比较"
            for name, rows in (("dictionary-recode", []), ("dictionary-stale", [2, 3])):
                out = folder.with_name(folder.name + name)
                path = fixture(name)
                report = json.loads(certified(path, out, int(bool(rows))))
                proof = (out / "Proof.lean").read_bytes()
                self.assertEqual(json.loads((out / "report.json").read_bytes()), report)
                self.assertEqual(report["diff"]["rows"], rows)
                self.assertEqual(report["matches"], not rows)
                self.assertEqual(report["snapshot_sha256"], hashlib.sha256(path.read_bytes()).hexdigest())
                self.assertEqual(report["proof_sha256"], hashlib.sha256(proof).hexdigest())
                self.assertGreaterEqual(report["declarations"], len(report["roots"]))
                self.assertIn("ArrowCase.decision", report["roots"])
                self.assertEqual(out.stat().st_mode & 0o077, 0)
                if rows:
                    old = "source.changedRows steps candidate = [2, 3]"
                    self.assertEqual(proof.decode().count(old), 1)
                    # Remove the dependent declarations, so the failure must
                    # come from recomputing the claimed indices in the kernel.
                    part = proof.decode().split("theorem positions")[0] + "end ArrowCase\n"
                    elaborate(part.replace(old, old.replace("2, 3", "2")), success=False)
            self.assertEqual(certified(fixture("descending"), folder, 2), b"")
            self.assertFalse(folder.exists())


if __name__ == "__main__":
    unittest.main()

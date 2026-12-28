#!/usr/bin/env python3
"""Replay an Arrow comparison in Lean and Nanoda. Proofs contain ALL raw buffers."""
import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from replay import ROOT, invoke, replay

ROOTS = ["ArrowCase." + name for name in ("slice", "statistics", "checked", "positions", "decision")]


def certify(data):
    # Read the input once. The same bytes drive the JSON report and the certificate.
    exe = ROOT / ".lake/build/bin/arrow-slice"
    process = subprocess.run([exe, "--emit-lean"], input=data, capture_output=True, check=False)
    if process.returncode not in (0, 1) or not process.stdout.startswith(b"import Arrow\n"):
        raise ValueError(process.stderr.decode(errors="replace").strip() or "no certificate")
    proof = process.stdout
    other = subprocess.run([exe, "--diff-limit", str(2**63 - 1)], input=data, capture_output=True, check=False)
    result = json.loads(other.stdout)
    rows = result["diff"]["rows"]
    if (other.returncode != process.returncode or result["ok"] != (not rows)
            or len(rows) != result["diff"]["mismatch_count"]
            or f"theorem checked : source.changedRows steps candidate = {rows} :=".encode() not in proof):
        raise ValueError("inconsistent CLI reports")

    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "Proof.lean").write_bytes(proof)
        out = invoke("lean", "-DwarningAsError=true", "-o", "Proof.olean", "Proof.lean", work=work)
        if b"sorryAx" in out:
            raise ValueError("unresolved proof obligation")
        invoke("leanchecker", "Proof", work=work)
        count = replay("Proof", ROOTS, work)
    return proof, {
        "matches": result["ok"], "diff": result["diff"],
        "snapshot_sha256": hashlib.sha256(data).hexdigest(),
        "proof_sha256": hashlib.sha256(proof).hexdigest(),
        "roots": ROOTS, "declarations": count,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("snapshot", type=Path, help="comparison JSON with source, optional slices and candidate")
    parser.add_argument("--output", type=Path, help="save Proof.lean and report.json in a new private directory")
    args = parser.parse_args()
    try:
        proof, report = certify(args.snapshot.read_bytes())
        encoded = json.dumps(report, indent=2)
        if args.output:
            args.output.mkdir(mode=0o700)
            (args.output / "Proof.lean").write_bytes(proof)
            (args.output / "report.json").write_text(encoded + "\n", encoding="utf-8")
    except (OSError, ValueError, LookupError, TypeError, StopIteration, RuntimeError) as error:
        # Reserve status 1 for a successfully proved mismatch.
        print(f"Certificate unavailable: {error}", file=sys.stderr)
        return 2
    print(encoded)
    return 0 if report["matches"] else 1


if __name__ == "__main__":
    sys.exit(main())

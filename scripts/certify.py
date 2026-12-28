#!/usr/bin/env python3
"""Replay an Arrow comparison in Lean and Nanoda. Proofs contain ALL raw buffers."""
import argparse
import hashlib
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from .replay import ROOT, invoke, replay
else:
    from replay import ROOT, invoke, replay

ROOTS = ["ArrowCase." + name for name in ("slice", "statistics", "checked", "positions", "decision")]
KEYED_ROOTS = ["ArrowKeyedCase." + name for name in
               ("statistics", "checked", "result", "keys", "alignment", "positions", "decision")]


def certify(data, *, by_id=False):
    # Read the input once. The same bytes drive the JSON report and the certificate.
    exe = ROOT / ".lake/build/bin/arrow-slice"
    flags = ["--by-id"] if by_id else []
    roots = KEYED_ROOTS if by_id else ROOTS
    process = subprocess.run([exe, *flags, "--emit-lean"], input=data, capture_output=True, check=False)
    if process.returncode not in (0, 1) or not process.stdout.startswith(b"import Arrow\n"):
        raise ValueError(process.stderr.decode(errors="replace").strip() or "no certificate")
    proof = process.stdout
    other = subprocess.run(
        [exe, *flags, "--diff-limit", str(2**63 - 1)], input=data, capture_output=True, check=False
    )
    result = json.loads(other.stdout)
    rows = result["diff"]["rows"]
    if by_id:
        literal = f"def verdict : Verdict := ⟨{result['moved_count']}, {rows}⟩"
    else:
        literal = f"theorem checked : source.changedRows steps candidate = {rows} :="
    if (other.returncode != process.returncode or result["ok"] != (not rows)
            or len(rows) != result["diff"]["mismatch_count"]
            or literal.encode() not in proof):
        raise ValueError("inconsistent CLI reports")

    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "Proof.lean").write_bytes(proof)
        # Avoid keeping several physical block proofs live concurrently.
        limits = ["-j", "1", "-s", "65536"] if by_id else []
        out = invoke("lean", *limits, "-DwarningAsError=true", "-o", "Proof.olean", "Proof.lean", work=work)
        if b"sorryAx" in out:
            raise ValueError("unresolved proof obligation")
        invoke("leanchecker", "Proof", work=work, lean_threads=1 if by_id else None)
        count = replay("Proof", roots, work)
    return proof, {
        "matches": result["ok"], "diff": result["diff"],
        "snapshot_sha256": hashlib.sha256(data).hexdigest(),
        "proof_sha256": hashlib.sha256(proof).hexdigest(),
        "roots": roots, "declarations": count,
        **({"moved_count": result["moved_count"]} if by_id else {}),
    }


def save_certificate(output, proof, report, *, snapshot=None):
    output.mkdir(mode=0o700)
    if snapshot is not None:
        (output / "snapshot.json").write_bytes(snapshot)
    (output / "Proof.lean").write_bytes(proof)
    (output / "report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("snapshot", type=Path, help="comparison JSON with source, optional slices and candidate")
    parser.add_argument("--by-id", action="store_true", help="check four columns and a one-to-one ID gather")
    parser.add_argument("--output", type=Path, help="save Proof.lean and report.json in a new private directory")
    args = parser.parse_args()
    try:
        data = args.snapshot.read_bytes()
        proof, report = certify(data, by_id=args.by_id)
        encoded = json.dumps(report, indent=2)
        if args.output:
            save_certificate(args.output, proof, report, snapshot=data if args.by_id else None)
    except (OSError, ValueError, LookupError, TypeError, StopIteration, RuntimeError) as error:
        # Reserve status 1 for a successfully proved mismatch.
        print(f"Certificate unavailable: {error}", file=sys.stderr)
        return 2
    print(encoded)
    return 0 if report["matches"] else 1


if __name__ == "__main__":
    sys.exit(main())

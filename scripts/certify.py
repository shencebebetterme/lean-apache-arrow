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
    from .keyed_binding import bind, digest
    from .replay import ROOT, invoke, replay
else:
    from keyed_binding import bind, digest
    from replay import ROOT, invoke, replay

ROOTS = ["ArrowCase." + name for name in ("slice", "statistics", "checked", "positions", "decision")]
KEYED_ROOTS = ["ArrowKeyedCase." + name for name in
               ("statistics", "checked", "result", "keys", "alignment", "positions", "decision")]

TAKE_ROOTS = KEYED_ROOTS + ["ArrowKeyedCase." + name for name in
                            ("checkedTake", "uniqueTake", "takeRows")]

TOKEN_ROOTS = KEYED_ROOTS + [
    "ArrowKeyedCase." + name for name in (
        "tokenLayout", "tokenChecked", "tokenResult", "tokenColumns", "tokenTotals",
        "tokenRows", "tokenWitness", "tokenDecision",
    )
]


BATCH_ROOTS = KEYED_ROOTS + [
    "ArrowKeyedCase." + name for name in (
        "batchChecked", "batchResult", "batchColumns", "batchRows", "batchOrdered",
        "batchWitness", "batchOutputs", "batchOverlap", "batchJointRows", "batchDecision",
        "batchGate", "firstPrediction",
    )
]


def _batch_report(result, proof):
    """Match all membership witnesses and intersections to their Lean declarations."""
    def optional(key):
        return "none" if key is None else f"some ({key})"

    fields = result["batches"]
    changes = fields["changes"]
    rows = [d["row"] for d in changes]
    output_rows = set(result["diff"]["rows"])
    both = [d for d in changes if d["row"] in output_rows]
    overlap = [d["row"] for d in both]
    if (rows != sorted(set(rows)) or rows != fields["rows"] or len(rows) != fields["mismatch_count"]
            or fields["first"] != (changes[0] if changes else None)
            or overlap != fields["overlap_rows"] or len(overlap) != fields["overlap_count"]
            or fields["first_overlap"] != (both[0] if both else None)
            or result["predictions_match"] != (not output_rows) or result["batches_match"] != (not rows)):
        raise ValueError("inconsistent batch or output positions")
    notes = []
    for d in changes:
        missing, added = d["missing_id"], d["added_id"]
        if (d["lost_peer"] != (missing is not None) or d["gained_peer"] != (added is not None)
                or missing == added or d["id"] in (missing, added)
                or min(d["expected_size"], d["actual_size"]) < 1):
            raise ValueError("inconsistent peer witness")
        notes.append(f"⟨{d['row']}, {d['candidate_row']}, ({d['id']}), ({d['expected_batch']}), "
                     f"({d['actual_batch']}), {d['expected_size']}, {d['actual_size']}, "
                     f"{optional(missing)}, {optional(added)}⟩")
    literal = f"def batchReport : List Batches.Witness := [{', '.join(notes)}]"
    joint = f"theorem batchOverlap : Batches.overlap verdict batchReport = {overlap} :="
    if literal.encode() not in proof or joint.encode() not in proof:
        raise ValueError("inconsistent batch certificate")
    return {"batches": fields, "predictions_match": not output_rows, "batches_match": not rows}


def _token_report(result, proof):
    """Bind every first-divergence witness to the exact Lean literal."""
    def optional(token):
        return "none" if token is None else f"some {token}"

    # Byte locations are native trace diagnostics. The certificate records
    # positions and token IDs independent of the Arrow chunk layout.
    fields = {k: v for k, v in result["tokens"].items() if k != "addresses"}
    changes = fields["changes"]
    if ([d["row"] for d in changes] != result["diff"]["rows"]
            or fields["first"] != (changes[0] if changes else None)):
        raise ValueError("inconsistent token positions")
    counts = {"early_stop": 0, "extra_suffix": 0, "substitution": 0}
    witnesses = []
    for d in changes:
        x, y = d["expected"], d["actual"]
        i = d["index"]
        if (x == y or not 0 <= i <= min(d["expected_length"], d["actual_length"])
                or (x is None) != (i == d["expected_length"])
                or (y is None) != (i == d["actual_length"])):
            raise ValueError("inconsistent token bounds")
        kind = "early_stop" if y is None else ("extra_suffix" if x is None else "substitution")
        if d["kind"] != kind:
            raise ValueError("inconsistent token event")
        counts[kind] += 1
        witnesses.append(f"⟨{d['row']}, {d['candidate_row']}, ({d['id']}), {i}, "
                         f"{d['expected_length']}, {d['actual_length']}, {optional(x)}, {optional(y)}⟩")
    literal = (f"def tokenReport : Tokens.Report := ⟨{fields['expected_count']}, "
               f"{fields['actual_count']}, [{', '.join(witnesses)}]⟩")
    for key, kind in (("substitution", "substitution"), ("early_stop", "earlyStop"), ("extra_suffix", "extraSuffix")):
        if (fields[key + "_count"] != counts[key]
                or f"tokenReport.count .{kind} = {counts[key]} ∧".encode() not in proof):
            raise ValueError("inconsistent token counts")
    if literal.encode() not in proof:
        raise ValueError("inconsistent token report")
    return fields


def generate(data, *, by_id=False, tokens=False, batches=False, files=None):
    """Rebuild the typed certificate and full report exclusively from trusted code and input bytes."""
    if tokens and batches:
        raise ValueError("choose either token or batch comparison")
    by_id = by_id or tokens or batches
    # Read the input once. The same bytes drive the JSON report and the certificate.
    exe = ROOT / ".lake/build/bin/arrow-slice"
    flags = ["--by-id"] if by_id else []
    if tokens:
        flags.append("--tokens")
    if batches:
        flags.append("--batches")
    ordinary = by_id and not (tokens or batches)
    if files is not None and not ordinary:
        raise ValueError("file binding requires ordinary keyed comparison")
    roots = BATCH_ROOTS if batches else TOKEN_ROOTS if tokens else TAKE_ROOTS if by_id else ROOTS
    process = subprocess.run([exe, *flags, "--emit-lean"], input=data, capture_output=True, check=False)
    if process.returncode not in (0, 1) or not process.stdout.startswith(b"import Arrow\n"):
        raise ValueError(process.stderr.decode(errors="replace").strip() or "no certificate")
    proof = process.stdout
    details = ["--trace"] if tokens or batches else ["--take-indices"] if ordinary else []
    other = subprocess.run(
        [exe, *flags, *details, "--diff-limit", str(2**63 - 1)], input=data, capture_output=True, check=False
    )
    result = json.loads(other.stdout)
    rows = result["diff"]["rows"]
    if by_id:
        literal = f"def verdict : Verdict := ⟨{result['moved_count']}, {rows}⟩"
    else:
        literal = f"theorem checked : source.changedRows steps candidate = {rows} :="
    passed = not rows and (not batches or not result["batches"]["changes"])
    if (other.returncode != process.returncode or other.returncode != int(not passed) or result["ok"] != passed
            or len(rows) != result["diff"]["mismatch_count"]
            or literal.encode() not in proof):
        raise ValueError("inconsistent CLI reports")

    extra = {"tokens": _token_report(result, proof)} if tokens else {}
    if batches:
        extra = _batch_report(result, proof)
    order = result.get("take_indices")
    if ordinary:
        proof = bind(data, proof, result, order, files)
        extra["take_sha256"] = digest(order)
        if files is not None:
            extra["files"] = files
    return proof, {
        "matches": result["ok"], "diff": result["diff"],
        "snapshot_sha256": hashlib.sha256(data).hexdigest(),
        "proof_sha256": hashlib.sha256(proof).hexdigest(),
        "roots": roots, **({"moved_count": result["moved_count"]} if by_id else {}), **extra,
    }, order


def certify(data, *, by_id=False, tokens=False, batches=False, files=None):
    proof, report, _ = generate(data, by_id=by_id, tokens=tokens, batches=batches, files=files)
    by_id = by_id or tokens or batches
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "Proof.lean").write_bytes(proof)
        # Avoid keeping several physical block proofs live concurrently.
        limits = ["-j", "1", "-s", "65536"] if by_id else []
        out = invoke("lean", *limits, "-DwarningAsError=true", "-o", "Proof.olean", "Proof.lean", work=work)
        if b"sorryAx" in out:
            raise ValueError("unresolved proof obligation")
        invoke("leanchecker", "Proof", work=work, lean_threads=1 if by_id else None)
        report["declarations"] = replay("Proof", report["roots"], work)
    return proof, report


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
    parser.add_argument("--tokens", action="store_true",
                        help="verify first divergences and include changed IDs and tokens (implies --by-id)")
    parser.add_argument("--batches", action="store_true",
                        help="check per-ID batch membership and outputs, including peer IDs (implies --by-id)")
    parser.add_argument("--output", type=Path, help="save Proof.lean and report.json in a new private directory")
    args = parser.parse_args()
    try:
        data = args.snapshot.read_bytes()
        proof, report = certify(data, by_id=args.by_id, tokens=args.tokens, batches=args.batches)
        encoded = json.dumps(report, indent=2)
        if args.output:
            save_certificate(args.output, proof, report, snapshot=data if args.by_id or args.tokens or args.batches else None)
    except (OSError, ValueError, LookupError, TypeError, StopIteration, RuntimeError) as error:
        # Reserve status 1 for a successfully proved mismatch.
        print(f"Certificate unavailable: {error}", file=sys.stderr)
        return 2
    print(encoded)
    return 0 if report["matches"] else 1


if __name__ == "__main__":
    sys.exit(main())

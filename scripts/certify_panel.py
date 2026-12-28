#!/usr/bin/env python3
"""Replay the per-question decisions of one normalized model matrix."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import pyarrow as pa
import pyarrow.parquet as pq

if __package__:
    from .panel_export import bind
    from .replay import invoke, replay
else:
    from panel_export import bind
    from replay import invoke, replay

ROOTS = ["PanelCase." + key for key in ("verified", "length", "ordered", "transitions", "totals")]
EVENTS = {"retained", "missed", "replacement", "loss", "gain"}
AGREEMENT = {
    "same_choice": "sameChoice", "new_choice": "newChoice", "split": "split",
    "converged": "converged", "neither": "neither",
}
BLOCK = 64


def counts(rows, n):
    return {
        "stable": sum(r["changed"] == 0 for r in rows),
        "mixed": sum(r["mixed"] for r in rows),
        "all_changed": sum(r["changed"] == n for r in rows),
        "opposite": sum(r["opposite"] for r in rows),
        **{kind: sum(r["agreement"] == kind for r in rows) for kind in AGREEMENT},
    }


def natural(value):
    if type(value) is not int or value < 0:
        raise ValueError("expected nonnegative integer labels, counts and sample IDs")
    return str(value)


def record(*fields):
    return "⟨" + ", ".join(fields) + "⟩"


def question(row):
    # No model name, file name or other free-form input enters Lean syntax.
    declarations = []
    for a, b, kind in zip(row["baseline"], row["candidate"], row["events"], strict=True):
        if kind not in EVENTS:
            raise ValueError("unexpected transition")
        declarations.append(record(natural(a), natural(b), "." + kind))
    booleans = [row[k] for k in ("mixed", "opposite", "baseline_unanimous", "candidate_unanimous")]
    if not all(type(value) is bool for value in booleans):
        raise ValueError("expected boolean outcome flags")
    mode = AGREEMENT[row["agreement"]]
    flags = ["true" if value else "false" for value in booleans]
    outcome = record(natural(row["changed"]), *flags, "." + mode)
    return record(natural(row["sample_id"]), natural(row["choices"]), natural(row["gold"]),
                  " :: ".join([*declarations, "[]"]), outcome)


def totals_term(rows, n):
    return record(*(natural(x) for x in counts(rows, n).values()))


def render(rows, n):
    parts = [
        "import Arrow.PanelReplay", "", "-- Private normalized choices. Model order is recorded separately.",
        "namespace PanelCase", "open Arrow.Panel.Replay", "",
        "set_option maxRecDepth 32768", "set_option maxHeartbeats 20000000", "",
    ]
    blocks, lo = [], 0
    for i in range(0, len(rows), BLOCK):
        block = rows[i:i + BLOCK]
        name = f"block{i // BLOCK}"
        records = " ::\n  ".join([*(question(row) for row in block), "[]"])
        summary = totals_term(block, n)
        hi = block[-1]["sample_id"] + 1
        parts.extend([
            f"def {name} : Block := ⟨\n  {records}, {summary}⟩",
            f"theorem {name}OK : Verified {n} {lo} {hi} {len(block)} {name} :=",
            "  checked (by decide +kernel)", "",
        ])
        blocks.append((name, name + "OK"))
        lo = hi
    while len(blocks) > 1:
        merged = []
        for i in range(0, len(blocks)-1, 2):
            (a, ha), (b, hb) = blocks[i:i+2]
            merged.append((f"(Block.concat {a} {b})", f"(Verified.concat {ha} {hb})"))
        blocks = merged + (blocks[-1:] if len(blocks) % 2 else [])
    matrix, decision = blocks[0]
    totals = totals_term(rows, n)
    parts.extend([
        f"def matrix : Block := {matrix}",
        f"theorem verified : Verified {n} 0 {lo} {len(rows)} matrix := {decision}",
        f"theorem length : matrix.rows.length = {len(rows)} := verified.length",
        "theorem ordered : (matrix.rows.map Question.id).Pairwise (· < ·) :=",
        "  (next_ordered verified.order).1",
        f"theorem transitions : ∀ q ∈ matrix.rows, q.Valid {n} := verified.transitions",
        f"theorem totals : aggregate matrix.rows = {totals} := by",
        "  rw [verified.totals]", "  rfl", "",
        "#print axioms ordered", "#print axioms transitions", "#print axioms totals", "end PanelCase", "",
    ])
    return "\n".join(parts).encode()


def certify(path, variant, output):
    if output.exists():
        raise ValueError("the proof folder must be new")
    raw = path.read_bytes()
    data = pq.read_table(pa.BufferReader(raw), filters=[("variant", "=", variant)])
    if not len(data):
        raise ValueError(f"no rows for variant {variant}")
    rows = sorted(data.to_pylist(), key=lambda r: r["sample_id"])
    names = rows[0]["models"]
    if not names or len(set(names)) != len(names) or any(r["models"] != names for r in rows):
        raise ValueError("ambiguous model order")
    proof = render(rows, len(names))
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "Proof.lean").write_bytes(proof)
        invoke("lean", "-j", "1", "-s", "65536", "-DwarningAsError=true", "-o", "Proof.olean",
               "Proof.lean", work=work)
        invoke("leanchecker", "Proof", work=work, lean_threads=1)
        totals = counts(rows, len(names))
        checked = replay("Proof", ROOTS, work, bind=lambda stream: bind(stream, rows, len(names), totals))
    record = {
        "variant": variant, "models": names, "questions": len(rows), "counts": totals,
        "exported_matrix_checked": True,
        "roots": ROOTS, "declarations": checked, "proof_sha256": hashlib.sha256(proof).hexdigest(),
        "parquet_sha256": hashlib.sha256(raw).hexdigest(),
    }
    output.mkdir(mode=0o700)
    (output / "Proof.lean").write_bytes(proof)
    (output / "report.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path, help="questions.parquet from arc_panel.py")
    parser.add_argument("--variant", required=True)
    parser.add_argument("--output", type=Path, required=True, help="new private proof directory")
    args = parser.parse_args()
    try:
        print(json.dumps(certify(args.path, args.variant, args.output), indent=2))
    except (OSError, ValueError, RuntimeError, TypeError, LookupError, pa.ArrowException) as exc:
        parser.exit(2, f"panel proof: {exc}\n")


if __name__ == "__main__":
    main()

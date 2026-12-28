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

ROOTS = ["PanelCase." + key for key in (
    "verified", "length", "ordered", "transitions", "totals", "grouped", "patternIds",
)]
CONSENSUS_ROOTS = ["PanelCase." + k for k in ("wrong", "riskCount", "riskAt", "riskByAgreement")]
EVENTS = ("retained", "missed", "gain", "loss", "replacement")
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


def group_term(rows, n, column=0):
    # This order is the field order of Groups.branch. Empty interior
    # branches stop immediately, even for a panel with many models.
    if column == n:
        keys = " :: ".join([*(natural(r["sample_id"]) for r in rows), "[]"])
        return f"(.ids ({keys}))"
    if not rows:
        return ".empty"
    buckets = {event: [] for event in EVENTS}
    for row in rows:
        buckets[row["events"][column]].append(row)
    return "(.branch " + " ".join(group_term(group, n, column + 1) for group in buckets.values()) + ")"


def by_events(rows):
    result = {}
    for row in rows:
        result.setdefault(tuple(row["events"]), []).append(row["sample_id"])
    for keys in result.values():
        keys.sort()
    return result


def check_patterns(patterns, variant, names, expected):
    raw = patterns.read_bytes()
    groups = pq.read_table(pa.BufferReader(raw), filters=[("variant", "=", variant)])
    actual = {}
    for row in groups.to_pylist():
        key = tuple(row["events"])
        ids = row["sample_ids"]
        if (row["models"] != names or key in actual or not ids
                or type(row["questions"]) is not int or row["questions"] != len(ids)
                or type(row["first_id"]) is not int or row["first_id"] != ids[0]
                or not all(type(i) is int for i in ids)):
            raise ValueError("invalid model order, repeated pattern, count or first sample ID")
        actual[key] = ids
    if expected != actual:
        raise ValueError("the pattern table groups the wrong sample IDs")
    return hashlib.sha256(raw).hexdigest()


def check_differences(path, variant, names, rows):
    """Recover every changed (ID, model, side, old, new) from the normalized history."""
    slots = [name.split("/") for name in names]
    if (len(slots) % 2 or any(len(s) != 2 or not s[0] for s in slots)
            or any(a[0] != b[0] or a[1] != "baseline" or b[1] != "candidate"
                   for a, b in zip(slots[::2], slots[1::2], strict=True))):
        raise ValueError("expected paired baseline and candidate slots in the history matrix")
    expected = {
        (r["sample_id"], model, side): (a, b) for r in rows
        for (model, side), a, b in zip(slots, r["baseline"], r["candidate"], strict=True)
        if a != b
    }
    raw = path.read_bytes()
    table = pq.read_table(pa.BufferReader(raw), filters=[("variant", "=", variant)])
    observed = {}
    for item in table.to_pylist():
        key = (item["sample_id"], item["model"], item["side"])
        if key in observed or any(type(item[k]) is not int for k in ("sample_id", "prior", "current")):
            raise ValueError("duplicate or invalid historical difference")
        observed[key] = (item["prior"], item["current"])
    if expected != observed:
        raise ValueError("the differences table disagrees with individual historical choices")
    return {"differences_sha256": hashlib.sha256(raw).hexdigest(), "different_choices": len(expected)}


def balanced(nodes, concat, compose):
    while len(nodes) > 1:
        merged = []
        for i in range(0, len(nodes)-1, 2):
            (a, ha), (b, hb) = nodes[i:i+2]
            merged.append((f"({concat} {a} {b})", f"({compose} {ha} {hb})"))
        nodes = merged + (nodes[-1:] if len(nodes) % 2 else [])
    return nodes[0]


def wrong_ids(rows):
    """Detect a new shared mistake from the choices, independently of any transition flags."""
    return sorted(r["sample_id"] for r in rows
                  if len(set(r["candidate"])) == 1 and r["candidate"][0] != r["gold"]
                  and r["baseline"] != r["candidate"])


def wrong_summary(ids):
    return {"questions": len(ids), "first_id": ids[0] if ids else None}


def render(rows, n, *, history=False, consensus=False):
    # Limit each large event-index reduction to one block. The index of
    # the entire panel is then a balanced merge of its checked pieces.
    segmented = n > 4 or len(rows) * n > 16384
    dependency = "Arrow.PatternMerge" if segmented or history else "Arrow.Patterns"
    if consensus:
        dependency = "Arrow.Consensus"
    parts = [
        f"import {dependency}", "", "-- Private normalized choices. Model order is recorded separately.",
        "namespace PanelCase", "open Arrow.Panel.Replay", "",
        "set_option maxRecDepth 32768", "set_option maxHeartbeats 20000000", "",
    ]
    blocks, pieces, changes, lo = [], [], [], 0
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
        if history:
            count = natural(sum(r["changed"] for r in block))
            parts.extend([
                f"theorem {name}Count : Groups.changeCount {name}.rows = {count} := by",
                "  decide +kernel", "",
            ])
            changes.append((name, name + "Count"))
        if segmented:
            piece = f"piece{i // BLOCK}"
            parts.extend([
                f"def {piece} : Groups := {group_term(block, n)}",
                f"theorem {piece}OK : Groups.ofRows {n} {name}.rows = {piece} := by",
                "  apply (Groups.equal_iff _ _).mp",
                "  decide +kernel", "",
            ])
            pieces.append((piece, piece + "OK"))
        lo = hi
    matrix, decision = balanced(blocks, "Block.concat", "Verified.concat")
    if segmented:
        tree, checked = balanced(pieces, "Groups.merge", "Groups.combine")
        evidence = [f"  {checked}"]
    else:
        tree = group_term(rows, n)
        evidence = ["  apply (Groups.equal_iff _ _).mp", "  decide +kernel"]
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
        f"def patterns : Groups := {tree}",
        f"theorem grouped : Groups.ofRows {n} matrix.rows = patterns :=" + ("" if segmented else " by"),
        *evidence, "",
        f"theorem patternIds (ks : Signature) (width : ks.length = {n}) :",
        "    Groups.lookup ks patterns = selected matrix.rows ks :=",
        "  Groups.exact_ids verified grouped ks width", "",
    ])
    if history:
        _, count_proof = balanced(changes, "Block.concat", "Groups.changeCount_concat")
        difference_count = natural(sum(r["changed"] for r in rows))
        parts.extend([
            f"theorem differentChoices : Groups.changeCount matrix.rows = {difference_count} :=",
            f"  {count_proof}", "",
            "theorem changeAt (id slot : Nat) :",
            f"    Groups.hit {n} patterns id slot ↔ ∃ q ∈ matrix.rows, q.id = id ∧",
            "      ∃ d, q.decisions[slot]? = some d ∧ d.baseline ≠ d.candidate :=",
            "  Groups.exact_changes verified grouped id slot",
            "#print axioms differentChoices",
            "#print axioms changeAt", "",
        ])
    if consensus:
        risks = wrong_ids(rows)
        ids = " :: ".join([*(natural(i) for i in risks), "[]"])
        parts.extend([
            f"def risks : List Nat := {ids}",
            "theorem wrong : wrongIds matrix.rows = risks := by decide +kernel",
            f"theorem riskCount : risks.length = {len(risks)} := by decide +kernel",
            "theorem riskAt (id : Nat) : id ∈ risks ↔ ∃ q ∈ matrix.rows, q.NewWrong ∧ q.id = id := by",
            "  rw [← wrong]", "  exact wrongIds_iff _ _",
            "theorem riskByAgreement (id : Nat) : id ∈ risks ↔ ∃ q ∈ matrix.rows, q.id = id ∧",
            "    (q.claim.agreement = .converged ∨ q.claim.agreement = .newChoice) ∧",
            "    ∀ d ∈ q.decisions, d.candidate ≠ q.gold := by",
            "  rw [← wrong]", "  exact verified.risks_iff _",
            "#print axioms riskAt", "#print axioms riskByAgreement", "",
        ])
    parts.extend([
        "#print axioms ordered", "#print axioms transitions", "#print axioms totals",
        "#print axioms patternIds", "end PanelCase", "",
    ])
    return "\n".join(parts).encode()


def check_proof(proof, roots, binding):
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "Proof.lean").write_bytes(proof)
        invoke("lean", "-j", "1", "-s", "65536", "-DElab.async=false", "-DwarningAsError=true",
               "-o", "Proof.olean", "Proof.lean", work=work, lean_threads=1)
        invoke("leanchecker", "Proof", work=work, lean_threads=1)
        return replay("Proof", roots, work, bind=binding)


def certify(path, variant, output, *, patterns=None, differences=None, consensus=False):
    if output.exists():
        raise ValueError("the proof folder must be new")
    raw = path.read_bytes()
    data = pq.read_table(pa.BufferReader(raw), filters=[("variant", "=", variant)])
    if not len(data):
        raise ValueError(f"no rows for variant {variant}")
    rows = sorted(data.to_pylist(), key=lambda r: r["sample_id"])
    names = rows[0]["models"]
    if (not isinstance(names, list) or not names or not all(isinstance(s, str) and s for s in names)
            or len(set(names)) != len(names) or any(r["models"] != names for r in rows)):
        raise ValueError("ambiguous model order")
    groups = by_events(rows)
    pattern_hash = check_patterns(patterns, variant, names, groups) if patterns is not None else None
    extra, roots, risks = {}, list(ROOTS), None
    if differences is not None:
        extra.update(check_differences(differences, variant, names, rows))
        roots.extend(["PanelCase.changeAt", "PanelCase.differentChoices"])
    if consensus:
        risks = wrong_ids(rows)
        extra["new_wrong_consensus"] = wrong_summary(risks)
        roots.extend(CONSENSUS_ROOTS)
    proof = render(rows, len(names), history=differences is not None, consensus=consensus)
    totals = counts(rows, len(names))
    checked = check_proof(proof, roots, lambda stream: bind(
        stream, rows, len(names), totals, groups, extra.get("different_choices"), risks))
    record = {
        "variant": variant, "models": names, "questions": len(rows), "counts": totals,
        "exported_matrix_checked": True, "exported_pattern_ids_checked": True,
        "distinct_patterns": len(groups), "patterns_sha256": pattern_hash,
        **extra, "roots": roots, "declarations": checked, "proof_sha256": hashlib.sha256(proof).hexdigest(),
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
    parser.add_argument("--patterns", type=Path, help="also verify all groups in this patterns.parquet")
    parser.add_argument("--differences", type=Path, help="check differences.parquet against a history matrix")
    parser.add_argument("--consensus", action="store_true", help="also certify every new unanimous error")
    parser.add_argument("--output", type=Path, required=True, help="new private proof directory")
    args = parser.parse_args()
    try:
        result = certify(args.path, args.variant, args.output, patterns=args.patterns,
                         differences=args.differences, consensus=args.consensus)
        print(json.dumps(result, indent=2))
    except (OSError, ValueError, RuntimeError, TypeError, LookupError, pa.ArrowException) as exc:
        parser.exit(2, f"panel proof: {exc}\n")


if __name__ == "__main__":
    main()

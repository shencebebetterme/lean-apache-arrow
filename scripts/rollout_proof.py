"""Check every uniform choice of reference vs candidate per model."""

import hashlib
import json

if __package__:
    from . import certify_panel as panel
else:
    import certify_panel as panel

ROOTS = ["RolloutCase." + name for name in (
    "enumerated", "allChoices", "affected", "passingPlans", "minimumPlans",
    "gate", "optimum", "unguarded",
)]
MEASURED = ["RolloutCase." + name for name in ("measured", "alignment", "measurement")]


def literal(items):
    return "(" + " :: ".join([*items, "[]"]) + ")"


def numbers(values):
    return literal(map(panel.natural, values))


def render(rows, n, entries, clean, minimum, substitute=None):
    base = panel.render(rows, n, consensus=True).decode()
    dependency = "Arrow.Substitution" if substitute else "Arrow.Rollout"
    base = base.replace("import Arrow.Consensus", "import " + dependency, 1)
    table = literal(f"({numbers(p)}, {numbers(ids)})" for p, ids in entries)
    success, least = (literal(map(numbers, group)) for group in (clean, minimum))
    evidence = f"""
namespace RolloutCase
open Arrow.Panel.Replay Arrow.Panel.Replay.Rollout PanelCase
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def proposals : List (List Nat × List Nat) := {table}
def passes : List (List Nat) := {success}
def minima : List (List Nat) := {least}

theorem enumerated :
    evaluate {n} ((matrix.rows.map project).filter possible) = proposals := by
  decide +kernel

theorem allChoices (p hits : List Nat) :
    (normalize {n} p, hits) ∈ proposals ↔ ids p (matrix.rows.map project) = hits := by
  rw [← enumerated]
  exact table_iff verified _ _

theorem affected (p : List Nat) (key : Nat) :
    (∃ hits, (normalize {n} p, hits) ∈ proposals ∧ key ∈ hits) ↔
      ∃ q ∈ matrix.rows, q.id = key ∧ Risk p (project q) := by
  rw [← enumerated]
  exact risk_at verified _ _

theorem passingPlans : passing proposals = passes := by decide +kernel
theorem minimumPlans : best proposals = minima := by decide +kernel

theorem gate (p : List Nat) :
    normalize {n} p ∈ passes ↔ Clean matrix p := by
  rw [← passingPlans, ← enumerated]
  exact clean_iff verified _

theorem optimum (p : List Nat) :
    normalize {n} p ∈ minima ↔ Optimal {n} matrix p := by
  rw [← minimumPlans, ← enumerated]
  exact optimal_iff verified _

theorem unguarded : ([], risks) ∈ proposals := by
  have raw : ids [] (matrix.rows.map project) = risks := (default_ids matrix.rows).trans wrong
  have no : normalize {n} [] = [] := by decide +kernel
  rw [← no]
  exact (allChoices [] risks).mpr raw

#print axioms affected
#print axioms optimum
#print axioms unguarded
"""
    if substitute:
        slot, records = substitute
        pairs = literal(f"({panel.natural(i)}, {panel.natural(v)})" for i, v in records)
        evidence += f"""
def replacement : List (Nat × Nat) := {pairs}
theorem measured : referenceColumn {panel.natural(slot)} matrix.rows = replacement := by decide +kernel
theorem alignment : replacement.map Prod.fst = matrix.rows.map Question.id := by
  rw [← measured]
  exact reference_ids verified (by decide)
theorem measurement (key choice : Nat) :
    (key, choice) ∈ replacement ↔ ∃ q ∈ matrix.rows, q.id = key ∧
      ∃ d, q.decisions[{slot}]? = some d ∧ d.baseline = choice := by
  rw [← measured]
  exact in_reference _ _ _ _
#print axioms alignment
#print axioms measurement
"""
    return (base + evidence + "end RolloutCase\n").encode()


def check_terms(terms, width, expected, clean, minimum):
    """Check the actual case table and solution lists in the replay stream."""
    root = "Arrow.Panel.Replay."
    policy = root + "Rollout."
    vectors = ("List", "Nat")

    def vector(expr):
        return [terms.natural(item) for item in terms.sequence(expr, "Nat")]

    ty, lhs, rhs = terms.call(terms.types["RolloutCase", "enumerated"], "Eq", 3)
    terms.call(ty, policy + "Table")
    terms.call(rhs, "RolloutCase.proposals")
    size, reduced = terms.call(lhs, policy + "evaluate", 2)
    if terms.natural(size) != width:
        raise ValueError("the exported policy table has the wrong model count")
    item, predicate, full = terms.call(reduced, "List.filter", 3)
    terms.call(item, policy + "Input")
    terms.call(predicate, policy + "possible")
    source, target, projection, rows = terms.call(full, "List.map", 4)
    terms.call(source, root + "Question")
    terms.call(target, policy + "Input")
    terms.call(projection, policy + "project")
    matrix, = terms.call(rows, root + "Block.rows", 1)
    terms.call(matrix, "PanelCase.matrix")

    table = terms.values["RolloutCase", "proposals"]
    entries = []
    for pair in terms.sequence(table, ("Prod", vectors, vectors)):
        left, right, plan, ids = terms.call(pair, "Prod.mk", 4)
        terms.type_expr(left, vectors)
        terms.type_expr(right, vectors)
        entries.append((vector(plan), vector(ids)))
    if entries != expected:
        raise ValueError("wrong rollback slots or affected IDs in the exported table")

    for name, op, field, plans in (
        ("passingPlans", "passing", "passes", clean), ("minimumPlans", "best", "minima", minimum),
    ):
        ty, lhs, rhs = terms.call(terms.types["RolloutCase", name], "Eq", 3)
        terms.type_expr(ty, ("List", policy + "Plan"))
        table, = terms.call(lhs, policy + op, 1)
        terms.call(table, "RolloutCase.proposals")
        terms.call(rhs, "RolloutCase." + field)
        elements = terms.sequence(terms.values["RolloutCase", field], vectors)
        if [vector(expr) for expr in elements] != plans:
            raise ValueError(f"wrong exported {field} list")


def check_measured(terms, slot, expected):
    ty, lhs, rhs = terms.call(terms.types["RolloutCase", "measured"], "Eq", 3)
    pairs = ("Prod", "Nat", "Nat")
    terms.type_expr(ty, ("List", pairs))
    terms.call(rhs, "RolloutCase.replacement")
    model, rows = terms.call(lhs, "Arrow.Panel.Replay.Rollout.referenceColumn", 2)
    matrix, = terms.call(rows, "Arrow.Panel.Replay.Block.rows", 1)
    terms.call(matrix, "PanelCase.matrix")
    actual = []
    for pair in terms.sequence(terms.values["RolloutCase", "replacement"], pairs):
        left, right, key, choice = terms.call(pair, "Prod.mk", 4)
        terms.call(left, "Nat")
        terms.call(right, "Nat")
        actual.append((terms.natural(key), terms.natural(choice)))
    if terms.natural(model) != slot or actual != expected:
        raise ValueError("the exported replacement column differs from the measured choices")


def certify(rows, names, entries, clean, minimum, output, *, substitute=None):
    if output.exists():
        raise ValueError("the proof folder must be new")
    n = len(names)
    proof = render(rows, n, entries, clean, minimum, substitute)
    roots = [*panel.ROOTS, *panel.CONSENSUS_ROOTS, *ROOTS]
    if substitute:
        roots.extend(MEASURED)
    totals = panel.counts(rows, n)
    patterns = panel.by_events(rows)
    risks = panel.wrong_ids(rows)

    def verify(stream):
        terms = panel.bind(stream, rows, n, totals, patterns, risks=risks)
        check_terms(terms, n, entries, clean, minimum)
        if substitute:
            check_measured(terms, *substitute)

    declarations = panel.check_proof(proof, roots, verify)
    record = {
        "models": names, "questions": len(rows), "counts": totals,
        "exported_matrix_checked": True, "exported_pattern_ids_checked": True,
        "exported_rollout_table_checked": True, "policies": len(entries),
        "passing_slots": clean, "minimum_slots": minimum,
        "roots": roots, "declarations": declarations,
        "proof_sha256": hashlib.sha256(proof).hexdigest(),
    }
    if substitute:
        record["replacement_slot"] = substitute[0]
        record["exported_replacement_checked"] = True
    output.mkdir(mode=0o700)
    (output / "Proof.lean").write_bytes(proof)
    (output / "report.json").write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")
    return record

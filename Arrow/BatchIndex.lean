import Arrow.Replay
import Std.Data.TreeMap.Lemmas

/-! Compare the equivalence relations induced by two batch assignments.
    The keys naming batches are local to each run. A group can be split,
    merged or both. A pair of lookups suffices to find a witness for each
    direction, even in large groups of otherwise identical requests. -/

namespace Arrow.Batches

open Keyed

namespace Index

/-- Within one group retain the first member and the first member mapped
    to another group. The order is always the original reference row order. -/
structure Summary where
  head : Pair
  different : Option Pair
  size : Nat

abbrev Cache := Std.TreeMap Int Summary
abbrev Label := Pair → Int

def prepend (g : Label) (q : Pair) (s : Option Summary) : Summary :=
  match s with
  | none => ⟨q, none, 1⟩
  | some tail =>
    let next := if g tail.head = g q then tail.different else some tail.head
    ⟨q, next, tail.size + 1⟩

def firstOther (g : Label) (p : Pair) : Option Summary → Option Pair
  | none => none
  | some s => if g s.head = g p then s.different else some s.head

def size : Option Summary → Nat
  | none => 0
  | some s => s.size

def build (f g : Label) (ps : List Pair) : Cache :=
  ps.foldr (fun q m => m.insert (f q) (prepend g q m[f q]?)) ∅

private theorem first_prepend (g : Label) (p q : Pair) (s : Option Summary) :
    firstOther g p (some (prepend g q s)) =
      if g q = g p then firstOther g p s else some q := by
  cases s <;> by_cases h : g q = g p <;> simp [firstOther, prepend, h]

private theorem size_prepend (g : Label) (q : Pair) (s : Option Summary) :
    size (some (prepend g q s)) = size s + 1 := by
  cases s <;> rfl

def conflict (f g : Label) (p q : Pair) : Bool :=
  decide (f q = f p ∧ g q ≠ g p)

/-- Indexed lookup equals a full scan for the first missing peer. Reversing
    the label functions gives the first additional peer. -/
theorem first_eq (f g : Label) (ps : List Pair) (p : Pair) :
    firstOther g p (build f g ps)[f p]? = ps.find? (conflict f g p) := by
  induction ps with
  | nil => simp [build, firstOther]
  | cons q ps ih =>
    change firstOther g p ((build f g ps).insert (f q)
      (prepend g q (build f g ps)[f q]?))[f p]? = _
    simp only [Std.TreeMap.getElem?_insert, List.find?_cons, Int.compare_eq_eq]
    by_cases same : f q = f p
    · rw [ite_eq_left same, same, first_prepend, ih]
      by_cases other : g q = g p <;> simp [conflict, same, other]
    · simp [conflict, same, ih]

theorem size_eq (f g : Label) (ps : List Pair) (k : Int) :
    size (build f g ps)[k]? = ps.countP (fun p => decide (f p = k)) := by
  induction ps with
  | nil => simp [build, size]
  | cons q ps ih =>
    change size ((build f g ps).insert (f q) (prepend g q (build f g ps)[f q]?))[k]? = _
    simp only [Std.TreeMap.getElem?_insert, Int.compare_eq_eq, List.countP_cons]
    by_cases same : f q = k
    · rw [ite_eq_left same, same, size_prepend, ih]
      simp
    · simp [same, ih]

end Index
end Arrow.Batches

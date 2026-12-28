import Arrow.BatchIndex

/-! Relate indexed split/merge detection to actual ID membership in
    the two original tables. Batch labels may be freely renamed. -/

namespace Arrow.Batches

open Keyed

def integer : Cell → Bool
  | .integer _ => true
  | _ => false

private def batch : Cell → Int
  | .integer n => n
  | _ => 0

def sample (p : Pair) := key p.1
def before (p : Pair) := batch p.1.1.2
def after (p : Pair) := batch p.2.1.2

def admissible (a : Alignment) : Bool :=
  a.pairs.all fun p => integer p.1.1.2 && integer p.2.1.2

def Member (x : Rows) (group id : Int) : Prop :=
  (id, Cell.integer group) ∈ x.entries

def Size (x : Rows) (group : Int) : Nat :=
  x.entries.countP fun e => decide (batch e.2 = group)

def SameMembers (x y : Rows) (s t : Int) : Prop :=
  ∀ id, Member x s id ↔ Member y t id

/-- A missing witness means inclusion, a supplied ID is a genuine
    counterexample to inclusion of the two groups. -/
structure Inclusion (x y : Rows) (s t : Int) (lost : Option Int) : Prop where
  complete : lost = none ↔ ∀ id, Member x s id → Member y t id
  witness : ∀ id, lost = some id → Member x s id ∧ ¬ Member y t id

theorem integer_eq {c : Cell} (h : integer c) : Cell.integer (batch c) = c := by
  cases c <;> simp_all [integer, batch]

theorem pair_labels {x y : Rows} {a : Alignment} (h : Aligned x y a) (good : admissible a)
    {p : Pair} (hp : p ∈ a.pairs) :
    (sample p, Cell.integer (before p)) = p.1.1 ∧
    (sample p, Cell.integer (after p)) = p.2.1 := by
  have ok : integer p.1.1.2 ∧ integer p.2.1.2 := by
    simpa only [Bool.and_eq_true] using List.all_eq_true.mp good p hp
  exact ⟨Prod.ext rfl (integer_eq ok.1), Prod.ext (h.keys p hp) (integer_eq ok.2)⟩

/-- Reuse one inclusion proof in each direction. The aligned pairs keep
    the same order even when the two batch maps exchange roles. -/
structure Prepared (x y : Rows) (ps : List Pair) (f g : Index.Label) : Prop where
  left : (ps.map fun p => (sample p, Cell.integer (f p))).Perm x.entries
  right : (ps.map fun p => (sample p, Cell.integer (g p))).Perm y.entries
  valid : Compatible x y

theorem prepare {x y : Rows} {a : Alignment} (h : Aligned x y a) (ok : admissible a) :
    Prepared x y a.pairs before after := by
  have l : a.pairs.map (fun p => (sample p, Cell.integer (before p))) = a.left :=
    List.map_inj_left.mpr fun _ hp => (pair_labels h ok hp).1
  have r : a.pairs.map (fun p => (sample p, Cell.integer (after p))) = a.right :=
    List.map_inj_left.mpr fun _ hp => (pair_labels h ok hp).2
  rw [h.left_eq] at l
  exact ⟨l ▸ List.Perm.refl _, r.symm ▸ h.right_perm, h.valid⟩

namespace Prepared

variable {x y : Rows} {ps : List Pair} {f g : Index.Label}

theorem swap (h : Prepared x y ps f g) : Prepared y x ps g f :=
  ⟨h.right, h.left, h.valid.candidate, h.valid.expected, h.valid.sameKeys.symm⟩

theorem size (h : Prepared x y ps f g) (k : Int) :
    Index.size (Index.build f g ps)[k]? = Size x k := by
  rw [Index.size_eq, Size, ← h.left.countP_eq, List.countP_map]
  rfl

theorem inclusion (h : Prepared x y ps f g) (p : Pair) :
    Inclusion x y (f p) (g p)
      ((Index.firstOther g p (Index.build f g ps)[f p]?).map sample) := by
  rw [Index.first_eq]
  cases found : ps.find? (Index.conflict f g p) with
  | none =>
    refine ⟨⟨fun _ => ?_, fun _ => rfl⟩, by simp⟩
    intro id member
    obtain ⟨q, hq, eq⟩ := List.mem_map.mp (h.left.mem_iff.mpr member)
    obtain ⟨keyEq, fg⟩ := Prod.mk.inj eq
    have same : g q = g p := by
      apply Classical.byContradiction
      intro missing
      exact (List.find?_eq_none.mp found q hq)
        (decide_eq_true ⟨Cell.integer.inj fg, missing⟩)
    exact h.right.mem_iff.mp (List.mem_map.mpr ⟨q, hq, by simp [keyEq, same]⟩)
  | some q =>
    have member := List.mem_of_find?_eq_some found
    have cross : f q = f p ∧ g q ≠ g p := by
      simpa only [Index.conflict, decide_eq_true_eq] using List.find?_some found
    have belongs : Member x (f p) (sample q) := h.left.mem_iff.mp
      (List.mem_map.mpr ⟨q, member, by simp [cross.1]⟩)
    have absent : ¬ Member y (g p) (sample q) := by
      intro there
      have unique : (y.entries.map Prod.fst).Nodup := by
        rw [Rows.entries_keys h.valid.candidate.rectangular]; exact h.valid.candidate.unique
      have actual : (sample q, Cell.integer (g q)) ∈ y.entries :=
        h.right.mem_iff.mp (List.mem_map.mpr ⟨q, member, rfl⟩)
      exact cross.2 (Cell.integer.inj (Prod.mk.inj (unique_entry unique actual there rfl)).2)
    refine ⟨⟨by simp, fun same => (absent (same _ belongs)).elim⟩, ?_⟩
    intro id foundId
    cases Option.some.inj foundId
    exact ⟨belongs, absent⟩

end Prepared
end Arrow.Batches

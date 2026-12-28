import Arrow.Rollout

/-! A third measured configuration can implement a reference slot
    whenever it returns that slot's answer for every supplied ID. -/

namespace Arrow.Panel.Replay.Rollout

def referenceColumn (slot : Nat) (rows : List Question) : List (Nat × Nat) :=
  rows.filterMap fun q => q.decisions[slot]?.map (fun d => (q.id, d.baseline))

theorem in_reference (slot id answer : Nat) (rows : List Question) :
    (id, answer) ∈ referenceColumn slot rows ↔ ∃ q ∈ rows, q.id = id ∧
      ∃ d, q.decisions[slot]? = some d ∧ d.baseline = answer := by
  simp [referenceColumn, List.mem_filterMap, Option.map_eq_some_iff]
  grind

theorem reference_ids {n lo hi size : Nat} {b : Block}
    (h : Verified n lo hi size b) {slot : Nat} (bound : slot < n) :
    (referenceColumn slot b.rows).map Prod.fst = b.rows.map Question.id := by
  suffices ∀ xs : List Question, (∀ q ∈ xs, q.Valid n) →
      (referenceColumn slot xs).map Prod.fst = xs.map Question.id from this _ h.transitions
  intro xs valid
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    have lt : slot < q.decisions.length := by rw [(valid q (by simp)).1]; exact bound
    have tail := ih fun x hx => valid x (by simp [hx])
    simp only [referenceColumn, List.filterMap_cons, List.getElem?_eq_getElem lt,
      Option.map_some, List.map_cons] at tail ⊢
    rw [tail]

end Arrow.Panel.Replay.Rollout

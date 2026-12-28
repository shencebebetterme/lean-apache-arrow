import Arrow.PatternMerge

/-! Keep an agreement-based acceptance rule from silently approving a
    new wrong answer when a model implementation changes. -/

namespace Arrow.Panel

theorem changed_unanimous_iff (row : List Vote) :
    ((outcome row).agreement = .converged ∨ (outcome row).agreement = .newChoice) ↔
    unanimous Vote.candidate row ∧ ∃ v ∈ row, v.baseline ≠ v.candidate := by
  have same (stable : (outcome row).changed = 0) (after : unanimous Vote.candidate row) :
      unanimous Vote.baseline row := by
    apply (unanimous_iff _ _).mpr
    intro a ha b hb
    have eq := (outcome_stable _).mp stable
    exact (eq a ha).trans (((unanimous_iff _ _).mp after a ha b hb).trans (eq b hb).symm)
  have changed : (outcome row).changed ≠ 0 ↔ ∃ v ∈ row, v.baseline ≠ v.candidate := by
    simp [ne_eq, outcome_stable]
  rw [← changed]
  cases a : unanimous Vote.baseline row <;> cases b : unanimous Vote.candidate row
  · simp [outcome, a, b]
  · have moved : (outcome row).changed ≠ 0 := by
      intro h
      simpa [a] using same h b
    simpa [outcome, a, b] using moved
  · simp [outcome, a, b]
  · simp [outcome, a, b]
    split <;> simp_all

namespace Replay

/-- Check the choices themselves. An existing unanimous error carried
    over unchanged is outside this regression criterion. -/
def Question.newWrong (q : Question) : Bool :=
  match q.decisions with
  | [] => false
  | head :: rest =>
      decide (head.candidate ≠ q.gold) &&
      rest.all (fun d => decide (d.candidate = head.candidate)) &&
      q.decisions.any (fun d => decide (d.baseline ≠ head.candidate))

def Question.NewWrong (q : Question) : Prop :=
  ∃ choice, choice ≠ q.gold ∧ (∀ d ∈ q.decisions, d.candidate = choice) ∧
    ∃ d ∈ q.decisions, d.baseline ≠ choice

theorem Question.newWrong_iff (q : Question) : q.newWrong ↔ q.NewWrong := by
  cases h : q.decisions with
  | nil => simp [newWrong, NewWrong, h]
  | cons d ds =>
    simp only [newWrong, NewWrong, h, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.any_eq_true, List.forall_mem_cons]
    constructor
    · rintro ⟨⟨wrong, same⟩, differs⟩
      exact ⟨_, wrong, ⟨rfl, same⟩, differs⟩
    · rintro ⟨choice, wrong, ⟨rfl, same⟩, differs⟩
      exact ⟨⟨wrong, same⟩, differs⟩

def wrongIds (rows : List Question) : List Nat :=
  rows.filterMap fun q => if q.newWrong then some q.id else none

theorem wrongIds_iff (rows : List Question) (id : Nat) :
    id ∈ wrongIds rows ↔ ∃ q ∈ rows, q.NewWrong ∧ q.id = id := by
  simp [wrongIds, List.mem_filterMap, Question.newWrong_iff]

theorem Question.Valid.newWrong_iff {n : Nat} {q : Question} (h : q.Valid n) :
    q.NewWrong ↔ (q.claim.agreement = .converged ∨ q.claim.agreement = .newChoice) ∧
      ∀ d ∈ q.decisions, d.candidate ≠ q.gold := by
  rw [h.2.2.2.2.1, changed_unanimous_iff, unanimous_iff]
  have eq (d e : Decision) :
      (q.vote d).candidate = (q.vote e).candidate ↔ d.candidate = e.candidate := by
    simp [Question.vote]
    omega
  have diff (d : Decision) :
      (q.vote d).baseline ≠ (q.vote d).candidate ↔ d.baseline ≠ d.candidate := by
    simp [Question.vote]
    omega
  simp only [Question.NewWrong, List.forall_mem_map, eq]
  constructor
  · rintro ⟨choice, wrong, same, d, hd, change⟩
    exact ⟨⟨fun a ha b hb => (same a ha).trans (same b hb).symm,
      q.vote d, List.mem_map_of_mem hd, (diff d).mpr (by rw [same d hd]; exact change)⟩,
      fun a ha => by rw [same a ha]; exact wrong⟩
  · rintro ⟨⟨same, v, hv, change⟩, wrong⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hv
    exact ⟨d.candidate, wrong _ hd, fun a ha => same _ ha _ hd, d, hd, (diff d).mp change⟩

/-- Select exactly the same IDs through the checked agreement categories. -/
theorem Verified.risks_iff {n lo hi size : Nat} {b : Block}
    (h : Verified n lo hi size b) (id : Nat) :
    id ∈ wrongIds b.rows ↔ ∃ q ∈ b.rows, q.id = id ∧
      (q.claim.agreement = .converged ∨ q.claim.agreement = .newChoice) ∧
      ∀ d ∈ q.decisions, d.candidate ≠ q.gold := by
  rw [wrongIds_iff]
  constructor
  · rintro ⟨q, hq, risk, key⟩
    exact ⟨q, hq, key, (h.transitions q hq).newWrong_iff.mp risk⟩
  · rintro ⟨q, hq, key, risk⟩
    exact ⟨q, hq, (h.transitions q hq).newWrong_iff.mpr risk, key⟩

end Replay
end Arrow.Panel

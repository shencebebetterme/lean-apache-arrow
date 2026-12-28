import Arrow.PanelReplay

/-! The change and agreement views each partition the questions. Opposing
    gains and losses cut across the first partition, but can only appear
    among the questions with disagreement on both paths. -/

namespace Arrow.Panel

theorem outcome_mixed (row : List Vote) :
    (outcome row).mixed ↔ (outcome row).changed ≠ 0 ∧ (outcome row).changed ≠ row.length := by
  change mixed row ↔ _
  simp [mixed_iff, outcome_stable, outcome_all]

theorem same_choice_stable {row : List Vote} (same : (outcome row).agreement = .sameChoice) :
    (outcome row).changed = 0 := by
  unfold outcome at *
  dsimp only at *
  split at same <;> split at same <;> try contradiction
  split at same <;> first | assumption | contradiction

namespace Replay

/-- The two partitions count each question once. The last three fields
    constrain which categories can overlap. -/
structure Partition (n : Nat) (c : Counts) : Prop where
  changes : c.stable + c.mixedRows + c.allChanged = n
  agreements : c.sameChoice + c.newChoice + c.split + c.converged + c.neither = n
  kept : c.sameChoice ≤ c.stable
  moved : c.newChoice ≤ c.allChanged
  opposing : c.oppositeRows ≤ c.neither

private theorem changes (row : List Vote) (pos : 0 < row.length) :
    ((outcome row).changed == 0).toNat + (outcome row).mixed.toNat +
      ((outcome row).changed == row.length).toNat = 1 := by
  have mixed := outcome_mixed row
  by_cases kept : (outcome row).changed = 0
  · have none : (outcome row).mixed = false := by simp_all
    simp [kept, none, Nat.ne_of_lt pos]
  by_cases moved : (outcome row).changed = row.length
  · have none : (outcome row).mixed = false := by simp_all
    simp [moved, none, Nat.ne_of_gt pos]
  have yes := mixed.mpr ⟨kept, moved⟩
  simp [yes, beq_false_of_ne kept, beq_false_of_ne moved]

private theorem opposing (q : Question)
    (both : (outcome (q.decisions.map q.vote)).opposite) :
    (outcome (q.decisions.map q.vote)).agreement = .neither := by
  let row := q.decisions.map q.vote
  have common (v : Vote) (hv : v ∈ row) : v.gold = .integer q.gold := by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
    rfl
  obtain ⟨⟨v, hv, wrong, now⟩, ⟨w, hw, correct, lost⟩⟩ := (opposite_iff row).mp both
  have before : ¬ unanimous Vote.baseline row := by
    intro h
    exact wrong (((unanimous_iff _ _).mp h v hv w hw).trans
      (correct.trans ((common _ hw).trans (common _ hv).symm)))
  have after : ¬ unanimous Vote.candidate row := by
    intro h
    exact lost (((unanimous_iff _ _).mp h w hw v hv).trans
      (now.trans ((common _ hv).trans (common _ hw).symm)))
  change (outcome row).agreement = _
  simp [outcome, before, after]

private theorem indicator (a b : Bool) (h : a → b) : a.toNat ≤ b.toNat := by
  cases a <;> cases b <;> simp_all

theorem Question.partition (q : Question) (pos : 0 < q.decisions.length) :
    Partition 1 q.counts := by
  let row := q.decisions.map q.vote
  have size : row.length = q.decisions.length := List.length_map _
  constructor
  · simpa only [counts, size] using changes row (by omega)
  · simp only [counts]
    cases (outcome (q.decisions.map q.vote)).agreement <;> rfl
  · apply indicator
    simp only [decide_eq_true_eq, beq_iff_eq]
    exact same_choice_stable
  · apply indicator
    simp only [decide_eq_true_eq, beq_iff_eq]
    intro h
    exact (new_choice_all h).trans size
  · apply indicator
    simp only [decide_eq_true_eq]
    exact opposing q

theorem aggregate_partition (xs : List Question) (pos : ∀ q ∈ xs, 0 < q.decisions.length) :
    Partition xs.length (aggregate xs) := by
  induction xs with
  | nil => exact ⟨rfl, rfl, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | cons q qs ih =>
    rw [List.forall_mem_cons] at pos
    obtain ⟨_, _, _, _, _⟩ := q.partition pos.1
    obtain ⟨_, _, _, _, _⟩ := ih pos.2
    constructor <;> simp only [aggregate, Counts.add, List.length_cons] <;> omega

theorem Verified.partition {models lo hi n : Nat} {b : Block}
    (h : Verified models lo hi n b) (pos : 0 < models) : Partition n b.summary := by
  rw [← h.length, ← h.totals]
  apply aggregate_partition
  intro q hq
  rw [(h.transitions q hq).1]
  exact pos

end Replay
end Arrow.Panel

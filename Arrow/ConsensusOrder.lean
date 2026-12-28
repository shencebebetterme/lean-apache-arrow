import Arrow.ModelOrder
import Arrow.Consensus

/-! The same unanimous error is detected across independent batch
    deliveries and permutations of the named model tracks. -/

namespace Arrow.Panel

def wrongAgreement (row : List Vote) : Prop :=
  ((outcome row).agreement = .converged ∨ (outcome row).agreement = .newChoice) ∧
    ∀ v ∈ row, v.candidate ≠ v.gold

theorem Replay.Question.Valid.wrongAgreement_iff {q : Replay.Question} {n : Nat}
    (valid : q.Valid n) : wrongAgreement (q.decisions.map q.vote) ↔ q.NewWrong := by
  have checked := valid.newWrong_iff
  obtain ⟨_, _, _, _, claim, _⟩ := valid
  have diff (d : Replay.Decision) :
      (q.vote d).candidate ≠ (q.vote d).gold ↔ d.candidate ≠ q.gold := by
    simp [Replay.Question.vote]
    omega
  rw [wrongAgreement, checked, claim]
  simp only [List.forall_mem_map, diff]

private def wrongReading : Int × Cell × Cell × Cell × Event → Prop
  | (_, gold, _, choice, _) => choice ≠ gold

private theorem all_wrong {row : List Vote} {tracks : List NamedTrack}
    (width : row.length = tracks.length) :
    (∀ v ∈ row, v.candidate ≠ v.gold) ↔
      ∀ entry ∈ assignments tracks row, wrongReading entry.2 := by
  have all : (∀ e ∈ row.map Vote.reading, wrongReading e) ↔
      (∀ v ∈ row, v.candidate ≠ v.gold) := by
    simp [Vote.reading, wrongReading]
  have readings : (assignments tracks row).map Prod.snd = row.map Vote.reading := by
    exact List.map_snd_zip (by simp [width])
  rw [← all, ← readings]
  simp only [List.forall_mem_map]

/-- If a question is flagged in a successful join, every delivery
    preserving the named decision pairs flags it too, and conversely. -/
theorem wrongAgreement_delivery {g : Keyed.Table} {xs ys zs : List NamedTrack} {a : Matrix}
    {i : Nat} {u : List Vote} (perm : xs.Perm ys) (labels : ys.map Prod.fst = zs.map Prod.fst)
    (sent : Delivery.DeliveredTracks (ys.map Prod.snd) (zs.map Prod.snd))
    (before : namedJoin g xs = some a) (line : a[i]? = some u) :
    ∃ b v, namedJoin g zs = some b ∧ b[i]? = some v ∧
      (wrongAgreement u ↔ wrongAgreement v) := by
  obtain ⟨b, v, after, other, pairs, same⟩ := named_delivery perm labels sent before line
  have left := (exact_join before).width _ (List.mem_iff_getElem?.mpr ⟨_, line⟩)
  have right := (exact_join after).width _ (List.mem_iff_getElem?.mpr ⟨_, other⟩)
  rw [List.length_map] at left right
  refine ⟨b, v, after, other, ?_⟩
  rw [wrongAgreement, wrongAgreement, same, all_wrong left, all_wrong right]
  simp only [pairs.mem_iff]

end Arrow.Panel

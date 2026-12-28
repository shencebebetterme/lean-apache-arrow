import Arrow.Migration

/-! Workers can finish in a different order in every model and variant.
    Identity and predictions, rather than row numbers, determine the outcome. -/

namespace Arrow.Panel

open Keyed

/-- A model's logical decision and its transition, omitting both input positions. -/
def Vote.reading (v : Vote) := (v.id, v.gold, v.baseline, v.candidate, v.event)

def logical (m : Matrix) := m.map (List.map Vote.reading)

/-- Corresponding baseline files preserve their complete ID/choice pairs.
    The two candidate files independently meet the same requirement. -/
def Reordered (ts us : List Track) : Prop :=
  ts.length = us.length ∧ ∀ (j : Nat) (t u : Track), ts[j]? = some t → us[j]? = some u →
    t.baseline.logical.entries.Perm u.baseline.logical.entries ∧
    t.candidate.logical.entries.Perm u.candidate.logical.entries

private theorem value_eq {r s : Rows} (valid : r.Valid) (same : r.entries.Perm s.entries)
    {k l : Int} {i j : Nat} {x y : Cell} (keys : k = l)
    (a : r.entries[i]? = some (k, x)) (b : s.entries[j]? = some (l, y)) : x = y := by
  have nd : (r.entries.map Prod.fst).Nodup := by
    rw [Rows.entries_keys valid.rectangular]
    exact valid.unique
  have left := List.mem_iff_getElem?.mpr ⟨i, a⟩
  have right := same.mem_iff.mpr (List.mem_iff_getElem?.mpr ⟨j, b⟩)
  exact (Prod.mk.inj (unique_entry nd left right keys)).2

/-- A complete join is invariant under independent file permutations and
    Arrow rechunking, provided the ordered answer key itself is unchanged. -/
theorem Exact.invariant {g g' : Table} {ts us : List Track} {a b : Matrix}
    (x : Exact g ts a) (y : Exact g' us b)
    (gold : g.logical.entries = g'.logical.entries) (order : Reordered ts us) :
    logical a = logical b := by
  unfold logical
  apply List.ext_getElem
  · simp [x.height, y.height, gold]
  intro i hi hi'
  simp only [List.length_map] at hi hi'
  simp only [List.getElem_map]
  have left := x.width _ (List.getElem_mem hi)
  have right := y.width _ (List.getElem_mem hi')
  apply List.ext_getElem
  · simp [left, right, order.1]
  intro j hj hj'
  simp only [List.length_map] at hj hj'
  simp only [List.getElem_map]
  have hts : j < ts.length := by rwa [← left]
  have hus : j < us.length := by rwa [← right]
  have t := List.getElem?_eq_getElem hts
  have u := List.getElem?_eq_getElem hus
  obtain ⟨_, _, before, after, _⟩ := x.columns t
  obtain ⟨gx, ax, bx⟩ := x.lookup t (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj)
  obtain ⟨gy, ay, by'⟩ := y.lookup u (List.getElem?_eq_getElem hi') (List.getElem?_eq_getElem hj')
  rw [gold] at gx
  obtain ⟨idEq, goldEq⟩ := Prod.mk.inj (Option.some.inj (gx.symm.trans gy))
  obtain ⟨l, r⟩ := order.2 j _ _ t u
  have baseline := value_eq before.valid.candidate l idEq ax ay
  have candidate := value_eq after.valid.candidate r idEq bx by'
  simp only [Vote.reading, Vote.event, idEq, goldEq, baseline, candidate]

end Arrow.Panel

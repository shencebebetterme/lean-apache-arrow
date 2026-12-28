import Arrow.DeliveryOrder

/-! Two runs may enumerate the same models in different orders. The model
    name has to travel with both prediction tables. Unanimity, gains and
    losses are independent of the order. -/

namespace Arrow.Panel

theorem outcome_perm {left right : List Vote} (p : left.Perm right) :
    outcome left = outcome right := by
  have same (read : Vote → Cell) : unanimous read left = unanimous read right := by
    rw [Bool.eq_iff_iff, unanimous_iff, unanimous_iff]
    simp only [p.mem_iff]
  simp only [outcome, mixed, opposite, p.countP_eq, p.any_eq, same]

abbrev NamedTrack := String × Track

def namedJoin (g : Keyed.Table) (models : List NamedTrack) : Option Matrix :=
  join g (models.map Prod.snd)

theorem namedJoin_iff {xs ys : List NamedTrack} (perm : xs.Perm ys) (g : Keyed.Table) :
    (∃ m, namedJoin g xs = some m) ↔ (∃ m, namedJoin g ys = some m) := by
  simp only [namedJoin, join_iff, List.forall_mem_map, perm.mem_iff]

private def atModel (g : Keyed.Table) (i : Nat) (model : NamedTrack) : Option (String × Vote) :=
  match g.align model.2.baseline, g.align model.2.candidate with
  | .ok a, .ok b => (column a b)[i]?.map fun v => (model.1, v)
  | _, _ => none

private theorem read_row {g : Keyed.Table} {models : List NamedTrack} {m : Matrix}
    {i : Nat} {row : List Vote} (ok : namedJoin g models = some m) (line : m[i]? = some row) :
    models.filterMap (atModel g i) = (models.map Prod.fst).zip row := by
  induction models generalizing m row with
  | nil => simp
  | cons model models ih =>
    rw [namedJoin, List.map_cons, join] at ok
    split at ok
    · rename_i a b tail ha hb ht
      obtain rfl := Option.some.inj ok
      simp only [prepend, List.getElem?_map, List.zip_eq_zipWith, List.getElem?_zipWith] at line
      cases vote : (column a b)[i]? with
      | none => simp [vote] at line
      | some v =>
        cases next : tail[i]? with
        | none => simp [next, vote] at line
        | some vs =>
          simp only [next, vote, Option.map_some, Option.some.injEq] at line
          cases line
          have head : atModel g i model = some (model.1, v) := by
            simp [atModel, ha, hb, vote]
          rw [List.filterMap_cons_some head, ih ht next]
          rfl
    · contradiction

/-- Reordering whole named tracks preserves every association, including
    the two original positions within each track. The per-question outcome
    needs no reindexing. -/
theorem named_permutation {g : Keyed.Table} {xs ys : List NamedTrack} {a b : Matrix}
    {i : Nat} {u v : List Vote} (perm : xs.Perm ys)
    (left : namedJoin g xs = some a) (right : namedJoin g ys = some b)
    (line : a[i]? = some u) (other : b[i]? = some v) :
    ((xs.map Prod.fst).zip u).Perm ((ys.map Prod.fst).zip v) ∧ outcome u = outcome v := by
  have pairs := perm.filterMap (atModel g i)
  rw [read_row left line, read_row right other] at pairs
  refine ⟨pairs, outcome_perm ?_⟩
  have hu := (exact_join left).width _ (List.mem_iff_getElem?.mpr ⟨_, line⟩)
  have hv := (exact_join right).width _ (List.mem_iff_getElem?.mpr ⟨_, other⟩)
  have votes := pairs.map Prod.snd
  rwa [List.map_snd_zip (by simp [hu]), List.map_snd_zip (by simp [hv])] at votes

private def clear (v : Vote) : Vote := { v with baselineRow := 0, candidateRow := 0 }

private theorem erase_positions (row : List Vote) : outcome (row.map clear) = outcome row := by
  have before : unanimous Vote.baseline (row.map clear) = unanimous Vote.baseline row := by
    cases row <;> simp [unanimous, List.all_map, Function.comp_def, clear]
  have after : unanimous Vote.candidate (row.map clear) = unanimous Vote.candidate row := by
    cases row <;> simp [unanimous, List.all_map, Function.comp_def, clear]
  simp only [outcome, before, after, mixed, opposite, List.any_map, List.countP_map,
    Function.comp_def]
  rfl

theorem outcome_logical {x y : List Vote} (eq : x.map Vote.reading = y.map Vote.reading) :
    outcome x = outcome y := by
  have clean := congrArg (List.map fun p : Int × Cell × Cell × Cell × Event =>
    Vote.mk p.1 p.2.1 p.2.2.1 p.2.2.2.1 0 0) eq
  simp only [List.map_map, Function.comp_def, Vote.reading] at clean
  change x.map clear = y.map clear at clean
  rw [← erase_positions x, ← erase_positions y, clean]

def assignments (models : List NamedTrack) (row : List Vote) :=
  (models.map Prod.fst).zip (row.map Vote.reading)

/-- First reorder whole model tracks with their labels. Then deliver
    independent ID/choice batches in arbitrary order within each table.
    A successful original join guarantees a successful result with the
    same named votes and joint outcome on every question. -/
theorem named_delivery {g : Keyed.Table} {xs ys zs : List NamedTrack} {a : Matrix}
    {i : Nat} {u : List Vote} (perm : xs.Perm ys) (labels : ys.map Prod.fst = zs.map Prod.fst)
    (sent : Delivery.DeliveredTracks (ys.map Prod.snd) (zs.map Prod.snd))
    (before : namedJoin g xs = some a) (line : a[i]? = some u) :
    ∃ b v, namedJoin g zs = some b ∧ b[i]? = some v ∧
      (assignments xs u).Perm (assignments zs v) ∧ outcome u = outcome v := by
  obtain ⟨m, middle⟩ := (namedJoin_iff perm g).mp ⟨a, before⟩
  obtain ⟨b, result⟩ := (sent.accepted g).mp ⟨m, middle⟩
  have bound : i < a.length := (List.getElem?_eq_some_iff.mp line).choose
  have j : i < m.length := by rwa [(exact_join middle).height, ← (exact_join before).height]
  have k : i < b.length := by rwa [(exact_join result).height, ← (exact_join before).height]
  refine ⟨b, b[i], result, List.getElem?_eq_getElem k, ?_⟩
  obtain ⟨pairs, summary⟩ := named_permutation perm before middle line (List.getElem?_eq_getElem j)
  have same := sent.join_eq g
  unfold namedJoin at middle
  rw [middle, result, Option.map_some, Option.map_some, Option.some.injEq] at same
  have atRow := congrArg (·[i]?) same
  simp only [logical, List.getElem?_map, List.getElem?_eq_getElem j, List.getElem?_eq_getElem k,
    Option.map_some, Option.some.injEq] at atRow
  refine ⟨?_, summary.trans (outcome_logical atRow)⟩
  have readings := pairs.map (Prod.map id Vote.reading)
  rw [← List.zip_map, ← List.zip_map, List.map_id, List.map_id, labels, atRow] at readings
  exact readings

end Arrow.Panel

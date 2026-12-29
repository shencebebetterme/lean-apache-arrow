import Arrow.NestedBuffers

/-!
Logical reference for a time-of-day filter followed by List flattening.
File row, Parquet row group, row within that group and child slot are
different coordinates. No coordinate is inferred from the payload.
-/

namespace Arrow.Nested

/-- Nonnegative timestamps, in microseconds, without a time zone. -/
abbrev Stamp := Option Nat
abbrev Groups := List (List Stamp)

structure Query where
  beforeUs : Nat
  atUs : Nat
  deriving DecidableEq

def Query.eval (q : Query) (ts : Stamp) : Option Bool :=
  ts.map fun t => decide (t < q.beforeUs ∧ t % 86400000000 = q.atUs)

structure Origin where
  file : Nat
  group : Nat
  row : Nat
  deriving DecidableEq

abbrev Owner := Origin × Nat
abbrev Entry := Origin × Row
abbrev Output := Owner × Child

/-- Number physical file rows across all preceding groups, including those
    with no matching timestamps. -/
def base (groups : Groups) (g : Nat) : Nat := ((groups.take g).map List.length).sum

private def locate (start : Nat) : Groups → List ((Nat × Nat) × Stamp)
  | [] => []
  | xs :: rest =>
    xs.zipIdx.map (fun x => ((start, x.2), x.1)) ++ locate (start + 1) rest

def number (groups : Groups) : List (Origin × Stamp) :=
  (locate 0 groups).zipIdx.map fun p => (⟨p.2, p.1.1.1, p.1.1.2⟩, p.1.2)

private theorem locate_at (groups : Groups) (start i g r : Nat) (t : Stamp) :
    (locate start groups)[i]? = some ((g, r), t) ↔
      ∃ j xs, groups[j]? = some xs ∧ g = start + j ∧ xs[r]? = some t ∧
        i = base groups j + r := by
  induction groups generalizing start i with
  | nil => simp [locate]
  | cons xs rest ih =>
    rw [locate]
    by_cases hi : i < xs.length
    · rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map, List.getElem?_zipIdx,
        List.getElem?_eq_getElem hi]
      simp only [Nat.zero_add, Option.map_some, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl, rfl⟩, rfl⟩
        exact ⟨0, xs, rfl, rfl, List.getElem?_eq_getElem hi, by simp [base]⟩
      · rintro ⟨j, ys, row, group, item, index⟩
        cases j with
        | zero =>
          simp [base] at row group index
          subst ys g r
          simp [List.getElem?_eq_getElem hi] at item
          exact ⟨⟨rfl, rfl⟩, item⟩
        | succ j =>
          simp [base] at index
          omega
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt hi),
        List.length_map, List.length_zipIdx, ih]
      constructor
      · rintro ⟨j, ys, row, group, item, index⟩
        refine ⟨j+1, ys, row, by omega, item, ?_⟩
        simp [base] at index ⊢
        omega
      · rintro ⟨j, ys, row, group, item, index⟩
        cases j with
        | zero =>
          simp [base] at row index
          subst ys
          have bound := (List.getElem?_eq_some_iff.mp item).choose
          omega
        | succ j =>
          refine ⟨j, ys, row, by omega, item, ?_⟩
          simp [base] at index ⊢
          omega

theorem number_at (groups : Groups) (i : Nat) (a : Origin) (t : Stamp) :
    (number groups)[i]? = some (a, t) ↔
      i = a.file ∧ ∃ xs, groups[a.group]? = some xs ∧ xs[a.row]? = some t ∧
        a.file = base groups a.group + a.row := by
  rw [number, List.getElem?_map, List.getElem?_zipIdx]
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨⟨⟨g, r⟩, ts⟩, hs, rfl⟩ := Option.map_eq_some_iff.mp hp
    cases he
    obtain ⟨j, xs, row, group, item, index⟩ := (locate_at _ _ _ _ _ _).mp hs
    simp only [Nat.zero_add] at group ⊢
    subst g
    exact ⟨trivial, xs, row, item, index⟩
  · rintro ⟨rfl, xs, row, item, index⟩
    have h := (locate_at groups 0 a.file a.group a.row t).mpr
      ⟨a.group, xs, row, (Nat.zero_add _).symm, item, index⟩
    simp [h]

/-- Stable filter on the entire file in original row order, followed by the
    logical list expansion. Neither step uses captured masks or output tags. -/
def reference (q : Query) (groups : Groups) (rows : List Row) : List Entry :=
  ((number groups).zip rows).filterMap fun p =>
    if q.eval p.1.2 = some true then some (p.1.1, p.2) else none

def expand (e : Entry) : List Output :=
  (e.2.getD []).zipIdx.map fun p => ((e.1, p.2), p.1)

private theorem mem_zip {α β : Type} {xs : List α} {ys : List β} {x : α} {y : β} :
    (x, y) ∈ xs.zip ys ↔ ∃ i : Nat, xs[i]? = some x ∧ ys[i]? = some y := by
  rw [List.mem_iff_getElem?, List.zip_eq_zipWith]
  apply exists_congr
  intro i
  rw [List.getElem?_zipWith]
  cases xs[i]? <;> cases ys[i]? <;> simp

/-- Includes selected null and empty lists. -/
theorem mem_reference (q : Query) (groups : Groups) (rows : List Row) (a : Origin) (x : Row) :
    (a, x) ∈ reference q groups rows ↔
      ∃ xs t, groups[a.group]? = some xs ∧ xs[a.row]? = some (some t) ∧
        a.file = base groups a.group + a.row ∧ t < q.beforeUs ∧
        t % 86400000000 = q.atUs ∧ rows[a.file]? = some x := by
  rw [reference, List.mem_filterMap]
  constructor
  · rintro ⟨⟨⟨b, ts⟩, y⟩, mem, keep⟩
    obtain ⟨i, loc, row⟩ := mem_zip.mp mem
    split at keep
    · rename_i pass
      cases keep
      obtain ⟨rfl, xs, group, item, index⟩ := (number_at _ _ _ _).mp loc
      cases ts with
      | none => contradiction
      | some t =>
        simp [Query.eval] at pass
        exact ⟨xs, t, group, item, index, pass.1, pass.2, row⟩
    · contradiction
  · rintro ⟨xs, t, group, item, index, early, time, row⟩
    refine ⟨((a, some t), x), mem_zip.mpr ⟨a.file, ?_, row⟩, ?_⟩
    · exact (number_at _ _ _ _).mpr ⟨rfl, xs, group, item, index⟩
    · simp [Query.eval, early, time]

private theorem mem_expand (b : Origin) (row : Row) (a : Origin) (k : Nat) (x : Child) :
    ((a, k), x) ∈ expand (b, row) ↔
      b = a ∧ ∃ children, row = some children ∧ children[k]? = some x := by
  cases row with
  | none => simp [expand]
  | some children =>
    simp only [expand, Option.getD_some, List.mem_map, List.zipIdx_eq_zip_range',
      ← List.range_eq_range', Prod.exists, Prod.mk.injEq, mem_zip]
    constructor
    · rintro ⟨y, j, ⟨i, item, pos⟩, ⟨rfl, rfl⟩, rfl⟩
      obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp pos
      rw [List.getElem_range] at he
      subst j
      exact ⟨rfl, _, rfl, item⟩
    · rintro ⟨rfl, ys, h, item⟩
      cases h
      have hk := (List.getElem?_eq_some_iff.mp item).choose
      exact ⟨x, k, ⟨k, item, List.getElem?_eq_some_iff.mpr
        ⟨by simpa using hk, List.getElem_range _⟩⟩, ⟨rfl, rfl⟩, rfl⟩

/-- Exact source lookup by all four coordinates. A present null struct is
    still a child. Masked spans and empty lists contribute no child. -/
theorem origin_iff (q : Query) (groups : Groups) (rows : List Row) (a : Origin) (k : Nat) (x : Child) :
    ((a, k), x) ∈ (reference q groups rows).flatMap expand ↔
      ∃ xs t children, groups[a.group]? = some xs ∧ xs[a.row]? = some (some t) ∧
        a.file = base groups a.group + a.row ∧ t < q.beforeUs ∧ t % 86400000000 = q.atUs ∧
        rows[a.file]? = some (some children) ∧ children[k]? = some x := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨b, row⟩, mem, hit⟩
    obtain ⟨rfl, children, rfl, item⟩ := (mem_expand _ _ _ _ _).mp hit
    obtain ⟨xs, t, group, ts, index, early, time, row⟩ := (mem_reference _ _ _ _ _).mp mem
    exact ⟨xs, t, children, group, ts, index, early, time, row, item⟩
  · rintro ⟨xs, t, children, group, ts, index, early, time, row, item⟩
    exact ⟨(a, some children), (mem_reference _ _ _ _ _).mpr ⟨xs, t, group, ts, index, early, time, row⟩,
      (mem_expand _ _ _ _ _).mpr ⟨rfl, children, rfl, item⟩⟩

theorem reference_order (q : Query) (groups : Groups) (rows : List Row) :
    (reference q groups rows).Pairwise (fun x y => x.1.file < y.1.file) := by
  have ordered : ((number groups).zip rows).Pairwise (fun x y => x.1.1.file < y.1.1.file) := by
    rw [List.pairwise_iff_getElem]
    intro i j _ _ lt
    simp [number, List.getElem_zipIdx, lt]
  apply ordered.filterMap
  intro a b lt x ha y hb
  split at ha <;> try contradiction
  split at hb <;> try contradiction
  cases ha
  cases hb
  exact lt

private theorem locate_stamps (groups : Groups) (start : Nat) :
    (locate start groups).map Prod.snd = groups.flatten := by
  induction groups generalizing start with
  | nil => rfl
  | cons xs rest ih =>
    rw [locate, List.map_append, ih, List.flatten_cons, List.map_map]
    exact congrArg (· ++ rest.flatten) (List.zipIdx_map_fst 0 xs)

/-- Forget group coordinates: the same sequence is obtained by numbering
    the flattened file before filtering, including null timestamp rows. -/
theorem number_file_stamps (groups : Groups) :
    (number groups).map (fun p => (p.1.file, p.2)) = groups.flatten.zipIdx.map Prod.swap := by
  rw [number, ← locate_stamps groups 0, ← List.map_zipIdx]
  simp [List.map_map, Function.comp_def]

end Arrow.Nested

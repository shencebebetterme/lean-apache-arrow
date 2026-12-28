import Arrow.Compare

/-! Exact mismatch counts with a bounded prefix of row numbers. The specification
    indexes logical lists. The executable traverses their tails in lockstep. -/

namespace Arrow

/-- An absent row differs even from a present null. -/
def differs : Option Cell → Option Cell → Bool
  | none, none => false
  | some x, some y => !x.equal y
  | _, _ => true

theorem differs_iff (x y : Option Cell) : differs x y = true ↔ x ≠ y := by
  cases x <;> cases y <;> simp [differs, ← Bool.not_eq_true, Cell.equal_iff]

/-- Declarative specification, including the entire longer tail of either list. -/
def mismatchRows (xs ys : List Cell) : List Nat :=
  (List.range (max xs.length ys.length)).filter fun i => differs xs[i]? ys[i]?

theorem mem_mismatchRows {xs ys : List Cell} {i : Nat} :
    i ∈ mismatchRows xs ys ↔ xs[i]? ≠ ys[i]? := by
  rw [mismatchRows, List.mem_filter, List.mem_range, differs_iff]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    apply Nat.lt_of_not_ge
    intro hi
    exact h ((List.getElem?_eq_none (by omega : xs.length ≤ i)).trans
      (List.getElem?_eq_none (by omega : ys.length ≤ i)).symm)

/-- Every trailing row without a counterpart contributes, even a present null. -/
theorem tail_mem_mismatchRows {xs ys : List Cell} {i : Nat}
    (missing : min xs.length ys.length ≤ i) (present : i < max xs.length ys.length) :
    i ∈ mismatchRows xs ys := by
  rw [mem_mismatchRows]
  by_cases h : i < xs.length
  · rw [List.getElem?_eq_getElem h, List.getElem?_eq_none (by omega : ys.length ≤ i)]
    exact Option.some_ne_none _
  · rw [List.getElem?_eq_none (by omega : xs.length ≤ i),
      List.getElem?_eq_getElem (by omega : i < ys.length)]
    exact (Option.some_ne_none _).symm

theorem mismatchRows_strict (xs ys : List Cell) :
    (mismatchRows xs ys).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

private theorem head_of_witness {xs ys : List Cell} {i : Nat}
    (diff : xs[i]? ≠ ys[i]?) (agree : xs.take i = ys.take i) :
    (mismatchRows xs ys).head? = some i := by
  have mem := mem_mismatchRows.mpr diff
  have strict := mismatchRows_strict xs ys
  cases h : mismatchRows xs ys with
  | nil => simp [h] at mem
  | cons j js =>
    rw [h] at mem strict
    have ji : j ≤ i := by
      rcases List.mem_cons.mp mem with e | hin
      · exact Nat.le_of_eq e.symm
      · exact Nat.le_of_lt (List.pairwise_cons.mp strict |>.1 i hin)
    have ij : i ≤ j := by
      apply Nat.le_of_not_gt
      intro lt
      have unequal := mem_mismatchRows.mp (show j ∈ mismatchRows xs ys by simp [h])
      apply unequal
      simpa [List.getElem?_take, lt] using congrArg (·[j]?) agree
    simp [Nat.le_antisymm ji ij]

private def targets (start remaining : Nat) (xs ys : List Cell) : List Nat :=
  ((List.range remaining).filter fun j => differs xs[j]? ys[j]?).map (start + ·)

private theorem targets_succ (i n : Nat) (xs ys : List Cell) :
    targets i (n+1) xs ys =
      let rest := targets (i+1) n xs.tail ys.tail
      if differs xs.head? ys.head? then i :: rest else rest := by
  simp only [targets, List.range_succ_eq_map, List.filter_cons, List.filter_map,
    Function.comp_def, List.head?_eq_getElem?, List.getElem?_tail]
  split <;> simp [Function.comp_def, Nat.add_comm, Nat.add_left_comm]

/-- Tail recursive. Count every mismatch, retaining at most `limit` indices.
    `saved` holds the retained prefix in reverse order. -/
private def scan (limit i count : Nat) (saved : List Nat) (xs ys : List Cell) :
    Nat → Nat × List Nat
  | 0 => (count, saved.reverse)
  | n+1 =>
    if differs xs.head? ys.head? then
      scan limit (i+1) (count+1) (if count < limit then i :: saved else saved) xs.tail ys.tail n
    else scan limit (i+1) count saved xs.tail ys.tail n

private theorem scan_spec (limit i count : Nat) (saved : List Nat) (xs ys : List Cell) (n : Nat) :
    scan limit i count saved xs ys n =
      let todo := targets i n xs ys
      (count + todo.length, saved.reverse ++ todo.take (limit - count)) := by
  induction n generalizing i count saved xs ys with
  | zero => simp [scan, targets]
  | succ n ih =>
    rw [scan, targets_succ]
    dsimp only
    split
    · rw [ih]
      by_cases room : count < limit
      · rw [ite_eq_left room, show limit - count = (limit - (count+1)) + 1 by omega, List.take_succ_cons]
        simp [Nat.add_assoc, Nat.add_comm]
      · rw [ite_eq_right room, show limit - count = 0 by omega, show limit - (count+1) = 0 by omega]
        simp [Nat.add_assoc, Nat.add_comm]
    · exact ih _ _ _ _ _

/-- `first` is preserved even when the requested list of indices has length zero. -/
structure DiffReport where
  expectedLength : Nat
  actualLength : Nat
  mismatchCount : Nat
  rows : List Nat
  first : Option Difference
  deriving Repr

/-- Count mismatches in a pair of decoded lists. Retain one internal index for
    the first witness if the caller requests a count without row numbers. -/
def diffRows (xs ys : List Cell) (limit : Nat) : DiffReport :=
  let (count, saved) := scan (max 1 limit) 0 0 [] xs ys (max xs.length ys.length)
  ⟨xs.length, ys.length, count, saved.take limit,
    saved.head?.map fun i => ⟨i, xs[i]?, ys[i]?⟩⟩

theorem diffRows_eq (xs ys : List Cell) (limit : Nat) :
    diffRows xs ys limit =
      let rows := mismatchRows xs ys
      ⟨xs.length, ys.length, rows.length, rows.take limit,
        rows.head?.map fun i => ⟨i, xs[i]?, ys[i]?⟩⟩ := by
  rw [diffRows, scan_spec]
  simp [targets, mismatchRows, List.take_take, List.head?_take,
    Nat.min_eq_left (Nat.le_max_right 1 limit), show max 1 limit ≠ 0 by omega]

namespace Chunked

/-- Compare by result position, including arbitrary independent chunk boundaries. -/
def diffSlice (source : Chunked) (steps : Plan) (candidate : Chunked) (limit : Nat) : DiffReport :=
  diffRows (source.slice steps).decode candidate.decode limit

/-- Both lengths, the full count, the bounded ordered prefix and the first
    unequal values are determined by the two logical columns alone. -/
theorem diffSlice_eq (source : Chunked) (steps : Plan) (candidate : Chunked) (limit : Nat) :
    source.diffSlice steps candidate limit =
      let xs := steps.logical source.logical
      let ys := candidate.logical
      let rows := mismatchRows xs ys
      ⟨xs.length, ys.length, rows.length, rows.take limit,
        rows.head?.map fun i => ⟨i, xs[i]?, ys[i]?⟩⟩ := by
  rw [diffSlice, slice_correct, candidate.decode_eq_logical, diffRows_eq]

/-- The full scan and the early-exit comparison always give identical witnesses. -/
theorem diffSlice_first (source : Chunked) (steps : Plan) (candidate : Chunked) (limit : Nat) :
    (source.diffSlice steps candidate limit).first = source.compareSlice steps candidate := by
  rw [diffSlice_eq]
  dsimp only
  cases result : source.compareSlice steps candidate with
  | none =>
    rw [(compareSlice_iff _ _ _).mp result]
    have h : mismatchRows candidate.logical candidate.logical = [] := by
      simp [mismatchRows, List.filter_eq_nil_iff, differs_iff]
    simp [h]
  | some d =>
    obtain ⟨he, ha, different, agree⟩ := compareSlice_witness result
    rw [he, ha] at different
    rw [head_of_witness different agree, Option.map_some, ← he, ← ha]

theorem diffSlice_zero_iff (source : Chunked) (steps : Plan) (candidate : Chunked) (limit : Nat) :
    (source.diffSlice steps candidate limit).mismatchCount = 0 ↔
      steps.logical source.logical = candidate.logical := by
  rw [← compareSlice_iff, ← diffSlice_first _ _ _ limit, diffSlice_eq]
  simp

theorem diffSlice_rows_length (source : Chunked) (steps : Plan)
    (candidate : Chunked) (limit : Nat) :
    let result := source.diffSlice steps candidate limit
    result.rows.length = min limit result.mismatchCount := by
  rw [diffSlice_eq]
  simp

/-- Truncating or extending a column by k rows always causes at least k mismatches. -/
theorem diffSlice_count_bounds (source : Chunked) (steps : Plan)
    (candidate : Chunked) (limit : Nat) :
    let r := source.diffSlice steps candidate limit
    let lo := min r.expectedLength r.actualLength
    let hi := max r.expectedLength r.actualLength
    hi - lo ≤ r.mismatchCount ∧ r.mismatchCount ≤ hi := by
  rw [diffSlice_eq]
  dsimp only
  constructor
  · let xs := steps.logical source.logical
    let ys := candidate.logical
    let lo := min xs.length ys.length
    let hi := max xs.length ys.length
    have tail : List.range' lo (hi - lo) ⊆ mismatchRows xs ys := by
      intro i mem
      have bounds := List.mem_range'_1.mp mem
      exact tail_mem_mismatchRows bounds.1 (by change i < hi; omega)
    simpa using (List.nodup_range' 1).length_le_of_subset tail
  · simpa [mismatchRows] using List.length_filter_le
      (fun i => differs (steps.logical source.logical)[i]? candidate.logical[i]?)
      (List.range (max (steps.logical source.logical).length candidate.logical.length))

/-- All unequal row indices, computed with one lockstep traversal. Used for
    concrete certificates where truncating the list could hide a change. -/
def changedRows (source : Chunked) (steps : Plan) (candidate : Chunked) : List Nat :=
  (source.diffSlice steps candidate (max (source.slice steps).length candidate.length)).rows

theorem changedRows_eq (source : Chunked) (steps : Plan) (candidate : Chunked) :
    source.changedRows steps candidate =
      mismatchRows (steps.logical source.logical) candidate.logical := by
  rw [changedRows, diffSlice_eq]
  dsimp only
  rw [slice_length, ← candidate.length_decode, candidate.decode_eq_logical]
  apply List.take_of_length_le
  unfold mismatchRows
  exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range)

theorem changedRows_empty_iff (source : Chunked) (steps : Plan) (candidate : Chunked) :
    source.changedRows steps candidate = [] ↔ steps.logical source.logical = candidate.logical := by
  rw [← diffSlice_zero_iff source steps candidate 0, diffSlice_eq, changedRows_eq]
  simp

theorem diffSlice_rechunk {a b c d : Chunked} (source : a.logical = b.logical)
    (candidate : c.logical = d.logical) (steps : Plan) (limit : Nat) :
    a.diffSlice steps c limit = b.diffSlice steps d limit := by
  rw [diffSlice_eq, diffSlice_eq, source, candidate]

end Chunked

end Arrow

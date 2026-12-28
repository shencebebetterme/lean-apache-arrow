import Arrow.Chunked

/-! Check a producer's materialized result against a slice of a source column.
    If they differ, report the first unequal row. A missing row and a present
    null are represented by `none` and `some .null` respectively. -/

namespace Arrow

mutual
def Cell.equal : Cell → Cell → Bool
  | .null, .null => true
  | .integer x, .integer y => decide (x = y)
  | .boolean x, .boolean y => decide (x = y)
  | .binary x, .binary y => decide (x = y)
  | .list x, .list y => Cell.equalList x y
  | _, _ => false

def Cell.equalList : List Cell → List Cell → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.equal y && Cell.equalList xs ys
  | _, _ => false
end

mutual
theorem Cell.equal_iff (x y : Cell) : x.equal y = true ↔ x = y := by
  cases x <;> cases y <;> simp only [Cell.equal, Cell.equalList_iff] <;> simp

theorem Cell.equalList_iff (x y : List Cell) : Cell.equalList x y = true ↔ x = y := by
  cases x <;> cases y <;> simp only [Cell.equalList, Bool.and_eq_true, Cell.equal_iff,
    Cell.equalList_iff] <;> simp
end

structure Difference where
  index : Nat
  expected : Option Cell
  actual : Option Cell
  deriving Repr

private def first (i : Nat) : List Cell → List Cell → Option Nat
  | [], [] => none
  | x :: xs, y :: ys => if x.equal y then first (i+1) xs ys else some i
  | _, _ => some i

private theorem first_none (i : Nat) (xs ys : List Cell) : first i xs ys = none ↔ xs = ys := by
  induction xs generalizing i ys with
  | nil => cases ys <;> simp [first]
  | cons x xs ih =>
    cases ys with
    | nil => simp [first]
    | cons y ys =>
      rw [first, List.cons.injEq]
      split
      · rename_i h
        simp [(Cell.equal_iff x y).mp h, ih]
      · rename_i h
        simp [mt (Cell.equal_iff x y).mpr h]

private theorem first_some (i j : Nat) (xs ys : List Cell) (eq : first i xs ys = some j) :
    i ≤ j ∧ xs[j-i]? ≠ ys[j-i]? ∧ xs.take (j-i) = ys.take (j-i) := by
  induction xs generalizing i ys with
  | nil =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have : i = j := Option.some.inj eq
      subst j
      simp
  | cons x xs ih =>
    cases ys with
    | nil =>
      have : i = j := Option.some.inj eq
      subst j
      simp
    | cons y ys =>
      rw [first] at eq
      split at eq
      · rename_i h
        rcases ih _ _ eq with ⟨lo, different, prefixEq⟩
        refine ⟨by omega, ?_, ?_⟩
        · rw [show j - i = (j - (i + 1)) + 1 by omega]
          exact different
        · rw [show j - i = (j - (i + 1)) + 1 by omega]
          simp only [List.take_succ_cons, prefixEq, (Cell.equal_iff x y).mp h]
      · rename_i h
        have : i = j := Option.some.inj eq
        subst j
        simp [mt (Cell.equal_iff x y).mpr h]

def difference (xs ys : List Cell) : Option Difference :=
  (first 0 xs ys).map (fun i => ⟨i, xs[i]?, ys[i]?⟩)

/-- The two arrays may have different physical offsets, chunking, and bytes under nulls. -/
def Chunked.compareSlice (source : Chunked) (steps : Plan) (candidate : Chunked) :
    Option Difference :=
  difference (source.slice steps).decode candidate.decode

theorem Chunked.compareSlice_iff (source : Chunked) (steps : Plan) (candidate : Chunked) :
    source.compareSlice steps candidate = none ↔ steps.logical source.logical = candidate.logical := by
  rw [compareSlice, slice_correct, candidate.decode_eq_logical]
  simp [difference, first_none]

/-- The mismatch report gives both logical rows and certifies that all earlier rows match. -/
theorem Chunked.compareSlice_witness {source candidate : Chunked} {steps : Plan} {d : Difference}
    (result : source.compareSlice steps candidate = some d) :
    let expected := steps.logical source.logical
    let actual := candidate.logical
    d.expected = expected[d.index]? ∧ d.actual = actual[d.index]? ∧
    d.expected ≠ d.actual ∧ expected.take d.index = actual.take d.index := by
  rw [compareSlice, slice_correct, candidate.decode_eq_logical, difference] at result
  cases h : first 0 (steps.logical source.logical) candidate.logical with
  | none => simp [h] at result
  | some i =>
    rw [h, Option.map_some] at result
    cases result
    simpa using (first_some _ _ _ _ h).2

end Arrow

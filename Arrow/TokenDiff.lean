import Arrow.TokenWindow

/-! Generation comparisons operate on exact token IDs. An absent suffix is
    distinct from every token, including zero. A terminal EOS participates
    in the same comparison as all other generated tokens. -/

namespace Arrow.Tokens

open Keyed

def isToken : Cell → Bool
  | .integer n => decide (0 ≤ n ∧ n < 2^31)
  | _ => false

def valid : Cell → Bool
  | .list cells => cells.all isToken
  | _ => false

private def number : Cell → Nat
  | .integer n => n.toNat
  | _ => 0

/-- Used only after validation. No null or negative value can alias token 0. -/
def values : Cell → List Nat
  | .list cells => cells.map number
  | _ => []

def encode (xs : List Nat) : Cell := .list (xs.map fun n => .integer (Int.ofNat n))

private theorem valid_cells (xs : List Cell) :
    xs.all isToken = true ↔
      xs = (xs.map number).map (fun n => Cell.integer (Int.ofNat n)) ∧
      ∀ n ∈ xs.map number, n < 2^31 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.all_cons, Bool.and_eq_true, ih]
    cases x <;> simp [isToken, number, and_assoc, and_left_comm]
    omega

theorem valid_iff (c : Cell) :
    valid c = true ↔ c = encode (values c) ∧ ∀ n ∈ values c, n < 2^31 := by
  cases c with
  | list xs => simpa only [values, valid, encode, Cell.list.injEq] using valid_cells xs
  | _ => simp [valid, encode]

/-- The first position after the common prefix. -/
def common : List Nat → List Nat → Nat
  | x :: xs, y :: ys => if x = y then common xs ys + 1 else 0
  | _, _ => 0

theorem common_spec (xs ys : List Nat) :
    let i := common xs ys
    i ≤ xs.length ∧ i ≤ ys.length ∧ xs.take i = ys.take i ∧
      (xs = ys ∨ xs[i]? ≠ ys[i]?) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [common]
  | cons x xs ih =>
    cases ys with
    | nil => simp [common]
    | cons y ys =>
      by_cases same : x = y
      · subst y
        simpa [common, List.take_succ_cons] using ih ys
      · simp [common, same]

theorem earlier {xs ys : List Nat} {j : Nat} (lt : j < common xs ys) :
    xs[j]? = ys[j]? := by
  have h := congrArg (·[j]?) (common_spec xs ys).2.2.1
  simpa [List.getElem?_take, lt] using h

/-- Once the sequences differ, no longer matching prefix exists. -/
theorem maximal {xs ys : List Nat} (ne : xs ≠ ys) (n : Nat) :
    xs.take n = ys.take n ↔ n ≤ common xs ys := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro gt
    apply (common_spec xs ys).2.2.2.resolve_left ne
    simpa [List.getElem?_take, gt] using congrArg (·[common xs ys]?) h
  · intro h
    simpa [List.take_take, Nat.min_eq_left h, Nat.min_eq_right h] using
      congrArg (List.take n) (common_spec xs ys).2.2.1

def StrictPrefix (xs ys : List Nat) : Prop :=
  xs.length < ys.length ∧ ys.take xs.length = xs

private theorem left_ended {xs ys : List Nat} (ne : xs ≠ ys) :
    xs[common xs ys]? = none ↔ StrictPrefix xs ys := by
  obtain ⟨left, right, eq, _⟩ := common_spec xs ys
  rw [List.getElem?_eq_none_iff]
  constructor
  · intro bound
    have h := Nat.le_antisymm left bound
    rw [h, List.take_length] at eq
    refine ⟨?_, eq.symm⟩
    apply Nat.lt_of_not_ge
    intro notLt
    exact ne (eq.trans (List.take_of_length_le notLt))
  · intro shorter
    apply (maximal ne _).mp
    rw [List.take_length, shorter.2]

private theorem common_comm (xs ys : List Nat) : common xs ys = common ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [common]
  | cons x xs ih =>
    cases ys with
    | nil => simp [common]
    | cons y ys => simp [common, ih ys, eq_comm]

inductive Kind where
  | substitution
  | earlyStop
  | extraSuffix
  deriving Repr, DecidableEq

structure Witness where
  row : Nat
  candidateRow : Nat
  id : Int
  index : Nat
  expectedLength : Nat
  actualLength : Nat
  expected : Option Nat
  actual : Option Nat
  deriving Repr, DecidableEq

def Witness.kind (d : Witness) : Kind :=
  if d.actual.isNone then .earlyStop
  else if d.expected.isNone then .extraSuffix
  else .substitution

def describe (p : Pair) (xs ys : List Nat) : Witness :=
  let i := common xs ys
  ⟨p.1.2, p.2.2, key p.1, i, xs.length, ys.length, xs[i]?, ys[i]?⟩

/-- Each witness includes lengths and the earliest differing optional
    token. Strict prefix cases include empty-vs-nonempty generations. -/
structure First (d : Witness) (xs ys : List Nat) : Prop where
  expectedLength : d.expectedLength = xs.length
  actualLength : d.actualLength = ys.length
  expected : d.expected = xs[d.index]?
  actual : d.actual = ys[d.index]?
  different : d.expected ≠ d.actual
  agree : ∀ i < d.index, xs[i]? = ys[i]?
  longest : ∀ n, xs.take n = ys.take n ↔ n ≤ d.index
  earlyStop : d.kind = .earlyStop ↔ StrictPrefix ys xs
  extraSuffix : d.kind = .extraSuffix ↔ StrictPrefix xs ys
  substitution : d.kind = .substitution ↔ d.expected.isSome ∧ d.actual.isSome

/-- A different candidate position cannot meet the first-divergence
    criterion for the same request. -/
theorem First.index_iff {d : Witness} {xs ys : List Nat} (h : First d xs ys) (j : Nat) :
    j = d.index ↔ xs[j]? ≠ ys[j]? ∧ ∀ i < j, xs[i]? = ys[i]? := by
  have ne : xs[d.index]? ≠ ys[d.index]? := by rw [← h.expected, ← h.actual]; exact h.different
  constructor
  · rintro rfl
    exact ⟨ne, h.agree⟩
  · rintro ⟨other, agree⟩
    exact Nat.le_antisymm (Nat.le_of_not_gt (fun gt => ne (agree _ gt)))
      (Nat.le_of_not_gt (fun lt => other (h.agree _ lt)))

theorem describe_first (p : Pair) {xs ys : List Nat} (ne : xs ≠ ys) :
    First (describe p xs ys) xs ys := by
  have different := (common_spec xs ys).2.2.2.resolve_left ne
  have lhs := left_ended ne
  have rhs := left_ended (Ne.symm ne)
  rw [common_comm ys xs] at rhs
  refine ⟨rfl, rfl, rfl, rfl, different, fun _ hi => earlier hi, maximal ne, ?_, ?_, ?_⟩
  · rw [← rhs]
    cases l : xs[common xs ys]? <;> cases r : ys[common xs ys]? <;>
      simp [Witness.kind, describe, l, r]
  · rw [← lhs]
    cases l : xs[common xs ys]? <;> cases r : ys[common xs ys]? <;>
      simp [Witness.kind, describe, l, r] at different ⊢
  · cases l : xs[common xs ys]? <;> cases r : ys[common xs ys]? <;>
      simp [Witness.kind, describe, l, r]

end Arrow.Tokens

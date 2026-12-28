import Std

/-! The library merge sort is efficient in the executable. Its well-founded
    recursion does not reduce directly in a proof by computation. For concrete
    certificates, use structural recursion on bounds and prove equality with
    the standard implementation, including the order of ties. -/

namespace Arrow.KernelSort
variable {α : Type}

private def merge (le : α → α → Bool) (xs ys : List α) : Nat → List α
  | 0 => xs ++ ys
  | fuel + 1 =>
    match xs, ys with
    | [], _ => ys
    | _, [] => xs
    | a :: as, b :: bs =>
      if le a b then a :: merge le as (b :: bs) fuel
      else b :: merge le (a :: as) bs fuel

private theorem merge_eq (le : α → α → Bool) (xs ys : List α) (fuel : Nat)
    (fits : xs.length + ys.length ≤ fuel) :
    merge le xs ys fuel = xs.merge ys le := by
  induction fuel generalizing xs ys with
  | zero =>
    have empty : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [empty, merge]
  | succ n ih =>
    cases xs with
    | nil => simp [merge]
    | cons a as =>
      cases ys with
      | nil => simp [merge]
      | cons b bs =>
        rw [merge, List.cons_merge_cons]
        simp only [List.length_cons] at fits
        split <;> rw [ih _ _ (by simp; omega)]

private def splitSort (le : α → α → Bool) (xs : List α) : Nat → List α
  | 0 => xs
  | fuel + 1 =>
    if xs.length ≤ 1 then xs else
    let half := (xs.length + 1) / 2
    let left := splitSort le (xs.take half) fuel
    let right := splitSort le (xs.drop half) fuel
    merge le left right xs.length

private theorem splitSort_eq (le : α → α → Bool) (xs : List α) (fuel : Nat)
    (fits : xs.length ≤ fuel) : splitSort le xs fuel = xs.mergeSort le := by
  induction fuel generalizing xs with
  | zero =>
    have empty : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [splitSort, empty]
  | succ fuel ih =>
    rw [splitSort]
    split
    · cases xs with
      | nil => simp
      | cons x xs =>
        have nil : xs = [] := List.length_eq_zero_iff.mp (by simp_all)
        simp [nil]
    · let half := (xs.length + 1) / 2
      have left : (xs.take half).length ≤ fuel := by simp [half]; omega
      have right : (xs.drop half).length ≤ fuel := by simp [half]; omega
      have eq := List.mergeSort_append (le := le) (xs.take half) (xs.drop half)
        (by simp [half]; omega) (by simp [half]; omega)
      rw [List.take_append_drop] at eq
      dsimp only
      rw [ih _ left, ih _ right, merge_eq _ _ _ _ (by simp; omega)]
      exact eq.symm

def sort (xs : List α) (le : α → α → Bool) : List α :=
  splitSort le xs xs.length

theorem sort_eq (xs : List α) (le : α → α → Bool) :
    sort xs le = xs.mergeSort le := splitSort_eq _ _ _ (Nat.le_refl _)

/-- A linear shortcut for naturally ordered IDs and already restored rows. -/
private def ordered (le : α → α → Bool) : List α → Bool
  | [] | [_] => true
  | a :: b :: rest => le a b && ordered le (b :: rest)

private theorem pairwise (le : α → α → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c) (xs : List α)
    (h : ordered le xs) : xs.Pairwise (fun a b => le a b) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b rest =>
      rw [ordered, Bool.and_eq_true] at h
      have tail := ih h.2
      refine List.pairwise_cons.mpr ⟨?_, tail⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | inside
      · exact h.1
      · exact trans a b c h.1 ((List.pairwise_cons.mp tail).1 _ inside)

def adaptive (xs : List α) (le : α → α → Bool)
    (_trans : ∀ a b c, le a b → le b c → le a c) : List α :=
  if ordered le xs then xs else sort xs le

theorem adaptive_eq (xs : List α) (le : α → α → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c) :
    adaptive xs le trans = xs.mergeSort le := by
  unfold adaptive
  split
  · rename_i h
    exact (List.mergeSort_of_pairwise (pairwise le trans xs h)).symm
  · exact sort_eq _ _

end Arrow.KernelSort

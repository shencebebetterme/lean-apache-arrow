import Arrow.Nested

/-! Independently replay the reported positions against the logical reference. -/

namespace Arrow.Nested

/-- Advance both cursors together. Indexing a materialized list repeatedly
    would make replay quadratic in the number of output children. -/
private def scan {α : Type} [DecidableEq α] (base : Nat) : List α → List α → List Nat
  | [], ys => List.range' base ys.length
  | xs, [] => List.range' base xs.length
  | x :: xs, y :: ys =>
    if x = y then scan (base+1) xs ys else base :: scan (base+1) xs ys

private theorem mem_scan {α : Type} [DecidableEq α] (base i : Nat) (xs ys : List α) :
    i ∈ scan base xs ys ↔ base ≤ i ∧ xs[i-base]? ≠ ys[i-base]? := by
  induction xs generalizing base ys with
  | nil =>
    simp only [scan, List.mem_range'_1, List.getElem?_nil, ne_eq, eq_comm (a := none),
      List.getElem?_eq_none_iff]
    omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [scan, List.mem_range'_1, List.getElem?_nil, ne_eq, List.getElem?_eq_none_iff]
      omega
    | cons y ys =>
      rw [scan]
      by_cases same : i = base
      · subst i
        by_cases h : x = y <;> simp [h, ih, Nat.not_succ_le_self]
      by_cases lt : i < base
      · by_cases h : x = y <;> simp [h, ih, same, Nat.not_le.mpr lt,
          show ¬ base + 1 ≤ i by omega]
      have off : i-base = i-(base+1)+1 := by omega
      by_cases h : x = y <;> simp [h, ih, same, Nat.le_of_not_gt lt,
        show base + 1 ≤ i by omega, off]

def differences {α : Type} [DecidableEq α] (expected actual : List α) : List Nat :=
  scan 0 expected actual

theorem mem_differences {α : Type} [DecidableEq α] {expected actual : List α} {i : Nat} :
    i ∈ differences expected actual ↔ expected[i]? ≠ actual[i]? := by
  simp [differences, mem_scan]

structure Observation where
  groups : Nat
  rows : Nat
  chunks : Nat
  maskChunks : Nat
  nullFlags : Nat
  selected : List Nat
  nullLists : Nat
  emptyLists : Nat
  children : Nat
  nullStructs : Nat
  nullFields : Nat
  parents : List Nat
  maskErrors : List Nat
  selectedErrors : List Nat
  nestedErrors : List Nat
  ownerErrors : List Nat
  payloadErrors : List Nat
  deriving DecidableEq

def Trace.report (t : Trace) : Observation :=
  let ref := t.expected
  let flat := ref.flatMap expand
  let rows := t.filtered.flatMap Chunk.logical
  let children := t.flat.flatMap Structs.logical
  ⟨t.groups.length, (number t.groups).length, t.source.length, t.masks.length, t.flags.count none,
    t.selected.map Origin.file, rows.count none, rows.count (some []), children.length,
    children.count none, children.count (some none), t.owners.map (·.1.file),
    differences t.target t.flags, differences (ref.map Prod.fst) t.selected,
    differences (ref.map Prod.snd) rows, differences (flat.map Prod.fst) t.owners,
    differences (flat.map Prod.snd) children⟩

theorem owner_error_iff {t : Trace} {i : Nat} :
    i ∈ t.report.ownerErrors ↔ ((t.expected.flatMap expand).map Prod.fst)[i]? ≠ t.owners[i]? :=
  mem_differences

end Arrow.Nested

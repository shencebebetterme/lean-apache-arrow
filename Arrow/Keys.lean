import Arrow.Diff

/-! Validate the row identity contract before checking any predictions.
    IDs must be non-null integers, distinct within each table and identical
    as sets. The payload may be any supported cell, including null. -/

namespace Arrow.Keyed

abbrev Entry := Int × Cell
abbrev Located := Entry × Nat

/-- The two columns can have entirely different chunk boundaries. -/
structure Table where
  ids : Chunked
  values : Chunked

structure Rows where
  ids : List Cell
  values : List Cell

def Table.logical (t : Table) : Rows := ⟨t.ids.logical, t.values.logical⟩
def Table.decode (t : Table) : Rows := ⟨t.ids.decode, t.values.decode⟩

theorem Table.decode_eq (t : Table) : t.decode = t.logical := by
  simp [decode, logical, Chunked.decode_eq_logical]

private def keyOf : Cell → Int
  | .integer n => n
  | _ => 0

/-- The fallback in `keyOf` is never used on accepted tables. -/
def Rows.keys (r : Rows) : List Int := r.ids.map keyOf

def Rows.entries (r : Rows) : List Entry := r.keys.zip r.values

structure Rows.Valid (r : Rows) : Prop where
  rectangular : r.ids.length = r.values.length
  integers : r.ids = r.keys.map Cell.integer
  unique : r.keys.Nodup

structure Compatible (x y : Rows) : Prop where
  expected : x.Valid
  candidate : y.Valid
  sameKeys : x.keys.Perm y.keys

inductive Side where
  | expected | candidate
  deriving Repr, DecidableEq

inductive Issue where
  | ragged (side : Side) (ids values : Nat)
  | invalidId (side : Side) (row : Nat)
  | duplicate (side : Side) (first second : Nat)
  | missing (expectedRow : Nat)
  | unexpected (candidateRow : Nat)
  deriving Repr, DecidableEq

def key (r : Located) : Int := r.1.1

/-- Retain original row positions through a stable sort on numeric IDs. -/
def Rows.sorted (r : Rows) : List Located :=
  r.entries.zipIdx.mergeSort (fun a b => decide (key a ≤ key b))

theorem Rows.sorted_perm (r : Rows) : r.sorted.Perm r.entries.zipIdx := List.mergeSort_perm ..

theorem Rows.sorted_keys (r : Rows) : (r.sorted.map key).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  unfold sorted
  have h := List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b))
    (by simp only [decide_eq_true_eq]; exact fun _ _ _ => Int.le_trans)
    (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => Int.le_total _ _) r.entries.zipIdx
  simpa only [decide_eq_true_eq] using h

theorem Rows.entries_keys {r : Rows} (rect : r.ids.length = r.values.length) :
    r.entries.map Prod.fst = r.keys := by
  exact List.map_fst_zip (by simp [keys, rect])

theorem Rows.entries_values {r : Rows} (rect : r.ids.length = r.values.length) :
    r.entries.map Prod.snd = r.values := by
  exact List.map_snd_zip (by simp [keys, rect])

theorem Rows.sorted_keys_perm {r : Rows} (rect : r.ids.length = r.values.length) :
    (r.sorted.map key).Perm r.keys := by
  have h := r.sorted_perm.map key
  have eq : r.entries.zipIdx.map key = r.keys := by
    change r.entries.zipIdx.map (Prod.fst ∘ Prod.fst) = _
    rw [← List.map_map, List.zipIdx_map_fst, entries_keys rect]
  rwa [eq] at h

private def invalidId (side : Side) (i : Nat) : List Cell → Option Issue
  | [] => none
  | .integer _ :: rest => invalidId side (i+1) rest
  | _ :: _ => some (.invalidId side i)

private theorem invalidId_none (side : Side) (i : Nat) (ids : List Cell) :
    invalidId side i ids = none ↔ ids = (ids.map keyOf).map Cell.integer := by
  induction ids generalizing i with
  | nil => simp [invalidId]
  | cons c ids ih =>
    cases c <;> simp [invalidId, keyOf, ih]

private def shape (side : Side) (r : Rows) : Option Issue :=
  if r.ids.length = r.values.length then invalidId side 0 r.ids
  else some (.ragged side r.ids.length r.values.length)

private theorem shape_none (side : Side) (r : Rows) :
    shape side r = none ↔ r.ids.length = r.values.length ∧ r.ids = r.keys.map Cell.integer := by
  unfold shape
  split <;> simp_all [invalidId_none, Rows.keys]

private def duplicate (side : Side) : List Located → Option Issue
  | [] | [_] => none
  | a :: b :: rest =>
    if key a = key b then some (.duplicate side a.2 b.2)
    else duplicate side (b :: rest)

private theorem duplicate_none (side : Side) (xs : List Located)
    (ordered : (xs.map key).Pairwise (· ≤ ·)) :
    duplicate side xs = none ↔ (xs.map key).Nodup := by
  induction xs with
  | nil => simp [duplicate]
  | cons a xs ih =>
    cases xs with
    | nil => simp [duplicate]
    | cons b rest =>
      simp only [List.map_cons] at ordered
      obtain ⟨lo, tail⟩ := List.pairwise_cons.mp ordered
      have ab := lo (key b) (by simp)
      rw [duplicate]
      split
      · rename_i eq
        simp [eq]
      · rename_i ne
        have absent : key a ∉ key b :: rest.map key := by
          intro member
          rcases List.mem_cons.mp member with eq | mem
          · exact ne eq
          · exact ne (Int.le_antisymm ab ((List.pairwise_cons.mp tail).1 (key a) mem))
        rw [ih tail]
        simp only [List.map_cons, List.nodup_cons, absent, not_false_eq_true, true_and]

private def unmatched : List Located → List Located → Option Issue
  | [], [] => none
  | a :: _, [] => some (.missing a.2)
  | [], b :: _ => some (.unexpected b.2)
  | a :: xs, b :: ys =>
    if key a = key b then unmatched xs ys
    else if key a < key b then some (.missing a.2) else some (.unexpected b.2)

private theorem unmatched_none (xs ys : List Located) :
    unmatched xs ys = none ↔ xs.map key = ys.map key := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [unmatched]
  | cons a xs ih =>
    cases ys with
    | nil => simp [unmatched]
    | cons b ys =>
      by_cases same : key a = key b
      · simp [unmatched, same, ih]
      · simp [unmatched, same]; split <;> simp

private theorem shapes_sorted {x y : Rows} (hx : x.ids.length = x.values.length)
    (hy : y.ids.length = y.values.length) :
    x.sorted.map key = y.sorted.map key ↔ x.keys.Perm y.keys := by
  have px := Rows.sorted_keys_perm hx
  have py := Rows.sorted_keys_perm hy
  constructor
  · intro e
    rw [e] at px
    exact px.symm.trans py
  · intro p
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ => Int.le_antisymm)
      x.sorted_keys y.sorted_keys (px.trans (p.trans py.symm))

/-- Common work is shared with the subsequent gather. No dictionary or hash
    table can silently overwrite an earlier value for a repeated ID. -/
def diagnose (x y : Rows) (xs ys : List Located) : Option Issue :=
  shape .expected x <|> shape .candidate y <|> duplicate .expected xs <|>
    duplicate .candidate ys <|> unmatched xs ys

private theorem or_none (a b : Option Issue) : (a <|> b) = none ↔ a = none ∧ b = none := by
  cases a <;> simp

theorem diagnose_iff (x y : Rows) :
    diagnose x y x.sorted y.sorted = none ↔ Compatible x y := by
  simp only [diagnose, or_none, shape_none, duplicate_none _ _ x.sorted_keys,
    duplicate_none _ _ y.sorted_keys, unmatched_none, and_assoc]
  constructor
  · rintro ⟨hx, ix, hy, iy, ux, uy, same⟩
    exact ⟨⟨hx, ix, (Rows.sorted_keys_perm hx).nodup_iff.mp ux⟩,
      ⟨hy, iy, (Rows.sorted_keys_perm hy).nodup_iff.mp uy⟩,
      (shapes_sorted hx hy).mp same⟩
  · rintro ⟨⟨hx, ix, ux⟩, ⟨hy, iy, uy⟩, same⟩
    exact ⟨hx, ix, hy, iy, (Rows.sorted_keys_perm hx).nodup_iff.mpr ux,
      (Rows.sorted_keys_perm hy).nodup_iff.mpr uy, (shapes_sorted hx hy).mpr same⟩

theorem Compatible.sorted_eq {x y : Rows} (h : Compatible x y) :
    x.sorted.map key = y.sorted.map key :=
  (shapes_sorted h.expected.rectangular h.candidate.rectangular).mpr h.sameKeys

end Arrow.Keyed

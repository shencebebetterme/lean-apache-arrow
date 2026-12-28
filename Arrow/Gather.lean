import Arrow.Keys

/-! Join the two sorted sequences, then restore the original source order.
    The resulting candidate positions are a permutation and specify a total
    gather of every candidate ID and prediction. -/

namespace Arrow.Keyed

abbrev Pair := Located × Located

structure Alignment where
  pairs : List Pair

def restore (xs ys : List Located) : Alignment :=
  ⟨(xs.zip ys).mergeSort (fun p q => decide (p.1.2 ≤ q.1.2))⟩

/-- Full check on decoded data. Sorting retains original row numbers and
    avoids a linear search through the candidate for each source row. -/
def align (x y : Rows) : Except Issue Alignment :=
  let xs := x.sorted
  let ys := y.sorted
  match diagnose x y xs ys with
  | some fault => .error fault
  | none => .ok (restore xs ys)

def Table.align (source candidate : Table) : Except Issue Alignment :=
  Keyed.align source.decode candidate.decode

/-- A matching assignment must cover the source in order, use every
    candidate row exactly once and match their actual IDs. -/
structure Aligned (x y : Rows) (a : Alignment) : Prop where
  valid : Compatible x y
  source : a.pairs.map Prod.fst = x.entries.zipIdx
  candidate : (a.pairs.map Prod.snd).Perm y.entries.zipIdx
  keys : ∀ p ∈ a.pairs, key p.1 = key p.2

private theorem restore_perm (xs ys : List Located) :
    (restore xs ys).pairs.Perm (xs.zip ys) := List.mergeSort_perm ..

private theorem restored (xs ys : List Located) :
    ((restore xs ys).pairs.map Prod.fst).Pairwise (fun a b => a.2 ≤ b.2) := by
  rw [List.pairwise_map]
  have h := List.pairwise_mergeSort (le := fun (p q : Pair) => decide (p.1.2 ≤ q.1.2))
    (by simp only [decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans)
    (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => Nat.le_total _ _)
    (xs.zip ys)
  simpa only [restore, decide_eq_true_eq] using h

private theorem source_order {rows : List Entry} {xs : List Located}
    (perm : xs.Perm rows.zipIdx) (ordered : xs.Pairwise (fun a b => a.2 ≤ b.2)) :
    xs = rows.zipIdx := by
  have orig : rows.zipIdx.Pairwise (fun a b => a.2 ≤ b.2) := by
    rw [← List.pairwise_map (f := Prod.snd) (R := (· ≤ ·)), List.zipIdx_map_snd]
    exact (List.pairwise_lt_range' 1).imp (fun h => Nat.le_of_lt h)
  apply List.Perm.eq_of_pairwise _ ordered orig perm
  intro a b ha hb ab ba
  have idx := Nat.le_antisymm ab ba
  have va := List.mem_zipIdx_iff_getElem?.mp (perm.mem_iff.mp ha)
  have vb := List.mem_zipIdx_iff_getElem?.mp hb
  rw [idx, vb] at va
  exact Prod.ext (Option.some.inj va.symm) idx

theorem align_iff (x y : Rows) : (∃ a, align x y = .ok a) ↔ Compatible x y := by
  rw [← diagnose_iff]
  unfold align
  dsimp only
  cases diagnose x y x.sorted y.sorted <;> simp

theorem align_sound {x y : Rows} {a : Alignment} (h : align x y = .ok a) :
    Aligned x y a := by
  unfold align at h
  dsimp only at h
  cases ok : diagnose x y x.sorted y.sorted with
  | some issue => simp [ok] at h
  | none =>
    rw [ok] at h
    cases h
    have valid := (diagnose_iff x y).mp ok
    have len := congrArg List.length valid.sorted_eq
    simp only [List.length_map] at len
    have perm := restore_perm x.sorted y.sorted
    have left := List.map_fst_zip (Nat.le_of_eq len)
    have right := List.map_snd_zip (Nat.le_of_eq len.symm)
    refine ⟨valid, ?_, ?_, ?_⟩
    · have reordered := perm.map Prod.fst
      rw [left] at reordered
      exact source_order (reordered.trans x.sorted_perm) (restored _ _)
    · have reordered := perm.map Prod.snd
      rw [right] at reordered
      exact reordered.trans y.sorted_perm
    · intro p hp
      have same : ((x.sorted.zip y.sorted).map Prod.fst).map key =
          ((x.sorted.zip y.sorted).map Prod.snd).map key := by
        rw [left, right, valid.sorted_eq]
      rw [List.map_map, List.map_map] at same
      exact List.map_inj_left.mp same p (perm.mem_iff.mp hp)

theorem Table.align_iff (x y : Table) :
    (∃ a, x.align y = .ok a) ↔ Compatible x.logical y.logical := by
  rw [Table.align, x.decode_eq, y.decode_eq, Keyed.align_iff]

theorem Table.align_sound {x y : Table} {a : Alignment} (h : x.align y = .ok a) :
    Aligned x.logical y.logical a := by
  rw [Table.align, x.decode_eq, y.decode_eq] at h
  exact Keyed.align_sound h

/-- `none` would indicate an out-of-bounds take. A real null is `some .null`. -/
def gather {α : Type} (positions : List Nat) (xs : List α) : List (Option α) :=
  positions.map fun i => xs[i]?

namespace Alignment

def positions (a : Alignment) : List Nat := a.pairs.map (fun p => p.2.2)
def left (a : Alignment) : List Entry := a.pairs.map (fun p => p.1.1)
def right (a : Alignment) : List Entry := a.pairs.map (fun p => p.2.1)
def expected (a : Alignment) : List Cell := a.left.map Prod.snd
def actual (a : Alignment) : List Cell := a.right.map Prod.snd
def movedCount (a : Alignment) : Nat := a.pairs.countP (fun p => p.1.2 != p.2.2)

end Alignment

namespace Aligned

variable {x y : Rows} {a : Alignment}

theorem left_eq (h : Aligned x y a) : a.left = x.entries := by
  simpa [Alignment.left, List.map_map, Function.comp_def] using
    congrArg (List.map Prod.fst) h.source

theorem right_perm (h : Aligned x y a) : a.right.Perm y.entries := by
  simpa [Alignment.right, List.map_map, Function.comp_def] using h.candidate.map Prod.fst

theorem expected_eq (h : Aligned x y a) : a.expected = x.values := by
  rw [Alignment.expected, h.left_eq, Rows.entries_values h.valid.expected.rectangular]

theorem right_keys (h : Aligned x y a) : a.right.map Prod.fst = x.keys := by
  have eq : a.left.map Prod.fst = a.right.map Prod.fst := by
    unfold Alignment.left Alignment.right
    rw [List.map_map, List.map_map, List.map_inj_left]
    exact h.keys
  rw [← eq, h.left_eq, Rows.entries_keys h.valid.expected.rectangular]

theorem permutation (h : Aligned x y a) :
    a.positions.Perm (List.range y.values.length) := by
  have len : y.entries.length = y.values.length := by
    simp [Rows.entries, Rows.keys, h.valid.candidate.rectangular]
  have p := h.candidate.map Prod.snd
  rw [List.zipIdx_map_snd, len, ← List.range_eq_range'] at p
  simpa only [Alignment.positions, List.map_map, Function.comp_def] using p

theorem gather_entries (h : Aligned x y a) :
    gather a.positions y.entries = a.right.map some := by
  unfold gather Alignment.positions Alignment.right
  rw [List.map_map, List.map_map, List.map_inj_left]
  intro p hp
  exact List.mem_zipIdx_iff_getElem?.mp
    (h.candidate.mem_iff.mp (List.mem_map_of_mem (f := Prod.snd) hp))

private theorem gather_map {α β : Type} (f : α → β) (is : List Nat) (xs : List α) :
    gather is (xs.map f) = (gather is xs).map (Option.map f) := by
  simp [gather, List.map_map, Function.comp_def, List.getElem?_map]

theorem gather_ids (h : Aligned x y a) :
    gather a.positions y.ids = x.ids.map some := by
  rw [h.valid.candidate.integers, h.valid.expected.integers,
    ← Rows.entries_keys h.valid.candidate.rectangular, ← h.right_keys,
    gather_map, gather_map, h.gather_entries]
  simp [List.map_map, Function.comp_def]

theorem gather_values (h : Aligned x y a) :
    gather a.positions y.values = a.actual.map some := by
  rw [← Rows.entries_values h.valid.candidate.rectangular, gather_map, h.gather_entries]
  simp [Alignment.actual, List.map_map, Function.comp_def]

/-- The moved-row statistic counts exactly the non-fixed points of the gather. -/
theorem movedCount_eq (h : Aligned x y a) :
    a.movedCount = a.positions.zipIdx.countP (fun p => p.1 != p.2) := by
  have indices : a.pairs.map (fun p => p.1.2) = List.range' 0 a.pairs.length := by
    have len := congrArg List.length h.source
    simp only [List.length_map, List.length_zipIdx] at len
    simpa [List.map_map, Function.comp_def, len] using congrArg (List.map Prod.snd) h.source
  have zip : a.positions.zipIdx = a.pairs.map (fun p => (p.2.2, p.1.2)) := by
    have fst : (a.pairs.map (fun p => (p.2.2, p.1.2))).map Prod.fst = a.positions := by
      simp [Alignment.positions, List.map_map, Function.comp_def]
    have snd : (a.pairs.map (fun p => (p.2.2, p.1.2))).map Prod.snd =
        List.range' 0 a.positions.length := by
      simpa [Alignment.positions, List.map_map, Function.comp_def] using indices
    exact (List.zip_of_prod (List.zipIdx_map_fst 0 a.positions)
      (List.zipIdx_map_snd 0 a.positions)).trans (List.zip_of_prod fst snd).symm
  rw [zip, List.countP_map]
  simp [Alignment.movedCount, Function.comp_def, bne_comm]

private theorem gather_injective {xs : List Cell} (uniq : xs.Nodup) {p q : List Nat}
    (bounds : ∀ j ∈ p, j < xs.length)
    (same : gather p xs = gather q xs) : p = q := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [gather]
  | cons i p ih =>
    cases q with
    | nil => simp [gather] at same
    | cons j q =>
      simp only [gather, List.map_cons, List.cons.injEq] at same
      have index := (List.Nodup.getElem?_inj (bounds i (by simp)) uniq).mp same.1
      exact List.cons.injEq .. |>.mpr
        ⟨index, ih (fun k hk => bounds k (List.mem_cons_of_mem _ hk)) same.2⟩

/-- Even a separately supplied gather must be this exact permutation if it
    recovers the expected IDs. Duplicating or omitting a position is impossible. -/
theorem unique_gather (h : Aligned x y a) {p : List Nat}
    (ids : gather p y.ids = x.ids.map some) : p = a.positions := by
  have uniq : y.ids.Nodup := by
    rw [h.valid.candidate.integers, List.Nodup, List.pairwise_map]
    exact h.valid.candidate.unique.imp (fun neq eq => neq (Cell.integer.inj eq))
  symm
  refine gather_injective uniq ?_ (h.gather_ids.trans ids.symm)
  intro j hj
  rw [h.valid.candidate.rectangular]
  exact List.mem_range.mp (h.permutation.mem_iff.mp hj)

end Aligned
end Arrow.Keyed

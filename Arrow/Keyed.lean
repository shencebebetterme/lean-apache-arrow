import Arrow.Gather

/-! Exact comparison of ID/prediction pairs. The position theorem is stated
    against membership in the original candidate rows, independently of the
    sort order used to gather the predictions. -/

namespace Arrow.Keyed

structure Verdict where
  movedCount : Nat
  changed : List Nat
  deriving Repr, DecidableEq

def Alignment.diff (a : Alignment) (limit : Nat) : DiffReport :=
  diffRows a.expected a.actual limit

def Alignment.verdict (a : Alignment) : Verdict :=
  ⟨a.movedCount, (a.diff a.pairs.length).rows⟩

/-- For replay. Invalid ID contracts have no verdict, even on empty payloads. -/
def assess (x y : Rows) : Option Verdict :=
  (align x y).toOption.map Alignment.verdict

def Table.check (x y : Table) : Option Verdict := assess x.decode y.decode

def Certified (x y : Rows) (v : Verdict) : Prop :=
  ∃ a, Aligned x y a ∧ a.verdict = v

theorem Table.check_iff (x y : Table) :
    (∃ v, x.check y = some v) ↔ Compatible x.logical y.logical := by
  rw [← Table.align_iff]
  unfold Table.check assess Table.align
  cases Keyed.align x.decode y.decode with
  | error _ =>
    change (∃ v, (none : Option Verdict) = some v) ↔ _
    simp
  | ok a => exact ⟨fun _ => ⟨a, rfl⟩, fun _ => ⟨a.verdict, rfl⟩⟩

theorem Table.certified {x y : Table} {v : Verdict} (h : x.check y = some v) :
    Certified x.logical y.logical v := by
  rw [Table.check, assess] at h
  cases e : Keyed.align x.decode y.decode with
  | error =>
    rw [e] at h
    change none = some v at h
    contradiction
  | ok a =>
    rw [e] at h
    exact ⟨a, Table.align_sound e, Option.some.inj h⟩

theorem Alignment.changed_eq (a : Alignment) :
    a.verdict.changed = mismatchRows a.expected a.actual := by
  rw [verdict, diff, diffRows_eq]
  dsimp only
  apply List.take_of_length_le
  unfold mismatchRows
  refine Nat.le_trans (List.length_filter_le ..) ?_
  simp [expected, actual, left, right]

/-- The fast bounded report is a prefix of the complete certificate. -/
theorem Alignment.diff_eq (a : Alignment) (limit : Nat) :
    (a.diff limit).expectedLength = a.pairs.length ∧
    (a.diff limit).actualLength = a.pairs.length ∧
    (a.diff limit).mismatchCount = a.verdict.changed.length ∧
    (a.diff limit).rows = a.verdict.changed.take limit := by
  rw [diff, diffRows_eq, changed_eq]
  simp [expected, actual, left, right]

private theorem unique_entry {xs : List Entry} (unique : (xs.map Prod.fst).Nodup)
    {p q : Entry} (hp : p ∈ xs) (hq : q ∈ xs) (same : p.1 = q.1) : p = q := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
  have bound : i < (xs.map Prod.fst).length := by
    rw [List.length_map]
    exact (List.getElem?_eq_some_iff.mp hi).choose
  have eq : i = j := (List.Nodup.getElem?_inj bound unique).mp (by
    simp only [List.getElem?_map, hi, hj, Option.map_some, same])
  rw [eq, hj] at hi
  exact (Option.some.inj hi).symm

namespace Aligned

variable {x y : Rows} {a : Alignment}

/-- The two physical row numbers selected for a source position recover
    entries with the same ID. The change flag compares exactly their payloads. -/
theorem pair_at (h : Aligned x y a) {i : Nat} {p : Pair} (hp : a.pairs[i]? = some p) :
    p.1.2 = i ∧ x.entries[i]? = some p.1.1 ∧ y.entries[p.2.2]? = some p.2.1 ∧
    key p.1 = key p.2 ∧ (i ∈ a.verdict.changed ↔ p.1.1.2 ≠ p.2.1.2) := by
  have mem := List.mem_iff_getElem?.mpr ⟨i, hp⟩
  have l := congrArg (·[i]?) h.source
  simp only [List.getElem?_map, hp, Option.map_some, List.getElem?_zipIdx, Nat.zero_add] at l
  cases e : x.entries[i]? with
  | none => simp [e] at l
  | some row =>
    rw [e, Option.map_some, Option.some.injEq] at l
    refine ⟨congrArg Prod.snd l, congrArg some (congrArg Prod.fst l.symm), ?_, h.keys p mem, ?_⟩
    · exact List.mem_zipIdx_iff_getElem?.mp (h.candidate.mem_iff.mp
        (List.mem_map_of_mem (f := Prod.snd) mem))
    · rw [a.changed_eq, mem_mismatchRows]
      simp [Alignment.expected, Alignment.actual, Alignment.left, Alignment.right,
        List.getElem?_map, hp]

/-- The first witness always identifies an actual matching-key pair, even
    if the caller has suppressed all positions by setting the limit to zero. -/
theorem first (h : Aligned x y a) {limit : Nat} {d : Difference}
    (hd : (a.diff limit).first = some d) :
    a.verdict.changed.head? = some d.index ∧
    ∃ p, a.pairs[d.index]? = some p ∧ x.entries[d.index]? = some p.1.1 ∧
      y.entries[p.2.2]? = some p.2.1 ∧ key p.1 = key p.2 ∧
      d.expected = some p.1.1.2 ∧ d.actual = some p.2.1.2 ∧ p.1.1.2 ≠ p.2.1.2 := by
  rw [Alignment.diff, diffRows_eq] at hd
  dsimp only at hd
  rw [← a.changed_eq] at hd
  cases head : a.verdict.changed.head? with
  | none => simp [head] at hd
  | some i =>
    rw [head, Option.map_some, Option.some.injEq] at hd
    subst d
    refine ⟨rfl, ?_⟩
    have mem : i ∈ a.verdict.changed := List.mem_of_mem_head? head
    cases hp : a.pairs[i]? with
    | none =>
      rw [a.changed_eq, mem_mismatchRows] at mem
      simp [Alignment.expected, Alignment.actual, Alignment.left, Alignment.right,
        List.getElem?_map, hp] at mem
    | some p =>
      obtain ⟨_, l, r, same, flag⟩ := h.pair_at hp
      refine ⟨p, rfl, l, r, same, ?_, ?_, flag.mp mem⟩ <;>
        simp [Alignment.expected, Alignment.actual, Alignment.left, Alignment.right,
          List.getElem?_map, hp]

/-- A changed index means the exact original ID/value pair is absent from
    the entire candidate. Matching label histograms do not suffice. -/
theorem positions (h : Aligned x y a) (i : Nat) :
    i ∈ a.verdict.changed ↔ ∃ p, x.entries[i]? = some p ∧ p ∉ y.entries := by
  rw [a.changed_eq, mem_mismatchRows, ← h.left_eq, Alignment.expected, Alignment.actual,
    List.getElem?_map, List.getElem?_map]
  have same : a.left.map Prod.fst = a.right.map Prod.fst := by
    rw [h.left_eq, Rows.entries_keys h.valid.expected.rectangular, h.right_keys]
  have len : a.left.length = a.right.length := by simp [Alignment.left, Alignment.right]
  by_cases hi : i < a.left.length
  · have hj : i < a.right.length := by omega
    have sameKey : a.left[i].1 = a.right[i].1 := by
      have eq := congrArg (·[i]?) same
      simpa [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using eq
    have inRight := h.right_perm.mem_iff.mp (List.getElem_mem hj)
    have unique : (y.entries.map Prod.fst).Nodup := by
      rw [Rows.entries_keys h.valid.candidate.rectangular]
      exact h.valid.candidate.unique
    have occurs : a.left[i] ∈ y.entries ↔ a.left[i].2 = a.right[i].2 := by
      constructor
      · exact fun present => congrArg Prod.snd (unique_entry unique present inRight sameKey)
      · intro eq
        rwa [Prod.ext sameKey eq]
    simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, occurs]
  · simp [List.getElem?_eq_none (by omega : a.left.length ≤ i),
      List.getElem?_eq_none (by omega : a.right.length ≤ i)]

theorem decision (h : Aligned x y a) :
    a.verdict.changed = [] ↔ x.entries.Perm y.entries := by
  constructor
  · intro empty
    have same : a.expected = a.actual := by
      apply List.ext_getElem?
      intro i
      apply Classical.byContradiction
      intro neq
      have member := mem_mismatchRows.mpr neq
      rw [← a.changed_eq, empty] at member
      contradiction
    have left : a.left = x.keys.zip a.expected :=
      List.zip_of_prod (by rw [h.left_eq, Rows.entries_keys h.valid.expected.rectangular]) rfl
    have right : a.right = x.keys.zip a.actual := List.zip_of_prod h.right_keys rfl
    have eq : a.left = a.right := by rw [left, right, same]
    rw [← h.left_eq, eq]
    exact h.right_perm
  · intro perm
    cases e : a.verdict.changed with
    | nil => rfl
    | cons i tail =>
      obtain ⟨p, hp, absent⟩ := (h.positions i).mp (by simp [e])
      exact (absent (perm.mem_iff.mp (List.mem_iff_getElem?.mpr ⟨i, hp⟩))).elim

end Aligned

namespace Certified

variable {x y : Rows} {v : Verdict}

theorem compatible (h : Certified x y v) : Compatible x y := by
  obtain ⟨_, a, _⟩ := h
  exact a.valid

theorem positions (h : Certified x y v) (i : Nat) :
    i ∈ v.changed ↔ ∃ p, x.entries[i]? = some p ∧ p ∉ y.entries := by
  obtain ⟨_, a, rfl⟩ := h
  exact a.positions i

theorem strictly_ordered (h : Certified x y v) : v.changed.Pairwise (· < ·) := by
  obtain ⟨a, _, rfl⟩ := h
  rw [a.changed_eq]
  exact mismatchRows_strict _ _

theorem decision (h : Certified x y v) : v.changed = [] ↔ x.entries.Perm y.entries := by
  obtain ⟨_, a, rfl⟩ := h
  exact a.decision

/-- All candidate positions are used once. Gathering by this permutation
    reproduces every ID, and its value disagreements give the certified rows. -/
theorem alignment (h : Certified x y v) :
    ∃ indices : List Nat, indices.Perm (List.range y.values.length) ∧
      gather indices y.ids = x.ids.map some ∧
      indices.zipIdx.countP (fun p => p.1 != p.2) = v.movedCount ∧
      ∀ i, i ∈ v.changed ↔ (x.values.map some)[i]? ≠ (gather indices y.values)[i]? := by
  obtain ⟨a, aligned, rfl⟩ := h
  refine ⟨a.positions, aligned.permutation, aligned.gather_ids, aligned.movedCount_eq.symm, ?_⟩
  intro i
  rw [a.changed_eq, mem_mismatchRows, aligned.gather_values, aligned.expected_eq,
    List.getElem?_map, List.getElem?_map]
  cases x.values[i]? <;> cases a.actual[i]? <;> simp

/-- A take plan is reusable by another system. Verify its effect on IDs
    and its payload differences follow, including nulls and nested values. -/
theorem take (h : Certified x y v) {indices : List Nat}
    (ids : gather indices y.ids = x.ids.map some) :
    indices.Perm (List.range y.values.length) ∧
      indices.zipIdx.countP (fun p => p.1 != p.2) = v.movedCount ∧
      ∀ i, i ∈ v.changed ↔ (x.values.map some)[i]? ≠ (gather indices y.values)[i]? := by
  obtain ⟨other, perm, same, moves, rows⟩ := h.alignment
  obtain ⟨a, aligned, _⟩ := h
  have unique := (aligned.unique_gather ids).trans (aligned.unique_gather same).symm
  rw [unique]
  exact ⟨perm, moves, rows⟩

end Certified
end Arrow.Keyed

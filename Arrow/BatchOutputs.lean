import Arrow.Batches
import Std.Data.TreeSet.Lemmas

/-! Joint evidence for batch composition and observed outputs. Both checks
    share the exact same ID columns. A changed batch is a separate failure
    even if a prediction happens to stay the same. -/

namespace Arrow.Batches

open Keyed

def overlap (v : Verdict) (r : List Witness) : List Nat :=
  let outputs := Std.TreeSet.ofList v.changed
  (r.map Witness.row).filter outputs.contains

namespace Certified

variable {x y : Rows} {r : List Witness}

theorem columns (h : Certified x y r) :
    (∀ c ∈ x.values, integer c) ∧ (∀ c ∈ y.values, integer c) := by
  obtain ⟨a, aligned, ok, _⟩ := h
  have valid (p : Pair) (hp : p ∈ a.pairs) :
      integer p.1.1.2 ∧ integer p.2.1.2 := by
    simpa only [Bool.and_eq_true] using List.all_eq_true.mp ok p hp
  constructor
  · rw [← aligned.expected_eq]
    intro c hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact (valid p hp).1
  · rw [← Rows.entries_values aligned.valid.candidate.rectangular]
    intro c hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (aligned.right_perm.mem_iff.mpr he)
    exact (valid p hp).2

theorem overlap_iff (h : Certified x y r) (v : Verdict) (i : Nat) :
    i ∈ overlap v r ↔ ChangedAt x y i ∧ i ∈ v.changed := by
  simp only [overlap, List.mem_filter, h.rows, Std.TreeSet.contains_ofList, List.contains_iff_mem]

/-- A different payload attached to the same physical ID column has
    an entry at the same position for the same key. -/
private theorem transfer {source target : Rows} (src : source.Valid) (dst : target.Valid)
    (same : source.ids = target.ids) {i : Nat} {id : Int} {label : Cell}
    (atRow : source.entries[i]? = some (id, label)) :
    ∃ value, target.entries[i]? = some (id, value) := by
  have eq : source.keys = target.keys := by simp only [Rows.keys, same]
  have hit : (source.entries[i]?).map Prod.fst = some id := by rw [atRow]; rfl
  rw [← List.getElem?_map, Rows.entries_keys src.rectangular, eq,
      ← Rows.entries_keys dst.rectangular, List.getElem?_map] at hit
  obtain ⟨⟨key, value⟩, row, rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨value, row⟩

/-- Recover both outputs of the specific ID that changed context. An
    output-difference flag is true exactly when these two values differ. -/
theorem outputs (h : Certified x y r) {source target : Rows} {v : Verdict}
    (output : Keyed.Certified source target v) (left : x.ids = source.ids)
    (right : y.ids = target.ids) {d : Witness} (member : d ∈ r) :
    ∃ expected actual,
      source.entries[d.row]? = some (d.id, expected) ∧
      target.entries[d.candidateRow]? = some (d.id, actual) ∧
      (d.row ∈ v.changed ↔ expected ≠ actual) := by
  have facts := (h.witness member).1
  obtain ⟨a, ha⟩ := transfer h.compatible.expected output.compatible.expected left facts.source
  obtain ⟨b, hb⟩ := transfer h.compatible.candidate output.compatible.candidate right facts.target
  refine ⟨a, b, ha, hb, ?_⟩
  have present := List.mem_iff_getElem?.mpr ⟨d.candidateRow, hb⟩
  rw [output.positions]
  constructor
  · rintro ⟨e, row, absent⟩ same
    rw [ha] at row
    rw [← Option.some.inj row, same] at absent
    exact absent present
  · intro ne
    exact ⟨_, ha, fun existsPair => ne (unique output.compatible.candidate existsPair present)⟩

theorem joint (h : Certified x y r) {source target : Rows} {v : Verdict}
    (output : Keyed.Certified source target v) :
    (v.changed = [] ∧ r = []) ↔
      source.entries.Perm target.entries ∧ ∀ i, ¬ ChangedAt x y i := by
  rw [h.decision, output.decision]

end Certified

/-- Assemble the shared physical ID columns before instantiating the
    outputs theorem. This avoids normalizing payloads to compare projections
    of two different tables during independent kernel replay. -/
theorem physical_outputs (sid tid sv tv sb tb : Chunked) {r : List Witness} {v : Verdict}
    (h : Certified (Table.mk sid sb).logical (Table.mk tid tb).logical r)
    (output : Keyed.Certified (Table.mk sid sv).logical (Table.mk tid tv).logical v)
    {d : Witness} (member : d ∈ r) :
    ∃ expected actual,
      (Table.mk sid sv).logical.entries[d.row]? = some (d.id, expected) ∧
      (Table.mk tid tv).logical.entries[d.candidateRow]? = some (d.id, actual) ∧
      (d.row ∈ v.changed ↔ expected ≠ actual) :=
  h.outputs output rfl rfl member

theorem check_iff (x y : Table) :
    (∃ r, check x y = some r) ↔ Compatible x.logical y.logical ∧
      (∀ c ∈ x.logical.values, integer c) ∧ (∀ c ∈ y.logical.values, integer c) := by
  constructor
  · rintro ⟨r, ok⟩
    exact ⟨(certified ok).compatible, (certified ok).columns⟩
  · rintro ⟨valid, left, right⟩
    obtain ⟨a, eq⟩ := (Table.align_iff x y).mpr valid
    have aligned := Table.align_sound eq
    have ok : admissible a := by
      rw [admissible, List.all_eq_true]
      intro p hp
      rw [Bool.and_eq_true]
      constructor
      · apply left
        rw [← aligned.expected_eq]
        exact List.mem_map_of_mem (f := Prod.snd)
          (List.mem_map_of_mem (f := fun p : Pair => p.1.1) hp)
      · apply right
        rw [← Rows.entries_values aligned.valid.candidate.rectangular]
        exact List.mem_map_of_mem (f := Prod.snd) (aligned.right_perm.mem_iff.mp
          (List.mem_map_of_mem (f := fun p : Pair => p.2.1) hp))
    refine ⟨changes a, ?_⟩
    unfold Table.align at eq
    simp [check, assess, eq, finish, ok]

/-- Kernel replay uses the verified structured merge sort. -/
def replayRows (x y : Rows) : Option (List Witness) :=
  let xs := Replay.sortKeys x
  let ys := Replay.sortKeys y
  match diagnose x y xs ys with
  | some _ => none
  | none =>
    let pairs := KernelSort.adaptive (xs.zip ys) (fun p q => decide (p.1.2 ≤ q.1.2))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans)
    finish ⟨pairs⟩

theorem replayRows_eq (x y : Rows) : replayRows x y = assess x y := by
  simp only [replayRows, Replay.sortKeys, KernelSort.adaptive_eq, assess, Keyed.align,
    Keyed.restore, Keyed.Rows.sorted]
  split <;> rename_i h <;> rw [h] <;> rfl

def replay (x y : Table) :=
  replayRows ⟨Replay.cells x.ids, Replay.cells x.values⟩
    ⟨Replay.cells y.ids, Replay.cells y.values⟩

theorem replay_eq (x y : Table) : replay x y = check x y := by
  simp only [replay, check, Replay.cells_eq, Table.decode, replayRows_eq]

/-- An independent concrete lookup for the first changed output. -/
def entry (x : Table) (i : Nat) :=
  (Rows.mk (Replay.cells x.ids) (Replay.cells x.values)).entries[i]?

def sameEntry (row : Option Entry) (id : Int) (value : Cell) : Bool :=
  match row with
  | none => false
  | some e => decide (e.1 = id) && e.2.equal value

theorem physical_entry {x : Table} {i : Nat} {id : Int} {value : Cell}
    (hit : sameEntry (entry x i) id value) : x.logical.entries[i]? = some (id, value) := by
  have eq : entry x i = x.logical.entries[i]? := by
    rw [← Table.decode_eq]
    simp only [entry, Replay.cells_eq, Table.decode]
  rw [eq] at hit
  cases found : x.logical.entries[i]? with
  | none => simp [sameEntry, found] at hit
  | some e =>
    obtain ⟨k, v⟩ := e
    simpa [sameEntry, found, Cell.equal_iff] using hit

end Arrow.Batches

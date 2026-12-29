import Arrow.NestedOrigin

/-!
Check the *observed* stages independently. The mask is compared to the
timestamp expression. The nested output is compared to stable physical
filtering by that mask. The writeback is compared to an expansion of the
observed nested output. The theorem composes these checks into one ordered
logical result, including the exact source of every flattened child.
-/

namespace Arrow.Nested

structure Trace where
  groups : Groups
  query : Query
  source : List Chunk
  masks : List Mask
  filtered : List Chunk
  selected : List Origin
  flat : List Structs
  owners : List Owner

/-- Keep exactly true. Both null and false drop the corresponding row. -/
def keep {α : Type} (flags : List (Option Bool)) (xs : List α) : List α :=
  (flags.zip xs).filterMap fun p => if p.1 = some true then some p.2 else none

def slots (e : Entry) : List Owner :=
  (List.range (e.2.getD []).length).map (e.1, ·)

namespace Trace

def flags (t : Trace) := t.masks.flatMap Mask.read
def target (t : Trace) := (number t.groups).map (fun p => t.query.eval p.2)
def written (t : Trace) := t.flat.flatMap fun c => c.window.collect c.read
def values (t : Trace) := t.filtered.flatMap Chunk.physical

def WellFormed (t : Trace) : Prop :=
  (∀ c ∈ t.source, c.WellFormed) ∧ (∀ c ∈ t.masks, c.WellFormed) ∧
  (∀ c ∈ t.filtered, c.WellFormed) ∧ (∀ c ∈ t.flat, c.WellFormed) ∧
  (number t.groups).length = (t.source.flatMap Chunk.logical).length ∧
  t.selected.length = (t.filtered.flatMap Chunk.logical).length ∧
  t.owners.length = (t.flat.flatMap Structs.logical).length

def validate (t : Trace) : Bool :=
  t.source.all Chunk.check && t.masks.all Mask.check && t.filtered.all Chunk.check &&
  t.flat.all Structs.check &&
  decide ((number t.groups).length = (t.source.flatMap Chunk.physical).length) &&
  decide (t.selected.length = t.values.length) && decide (t.owners.length = t.written.length)

theorem validate_iff (t : Trace) : t.validate = true ↔ t.WellFormed := by
  have chunks : Chunk.physical = Chunk.logical := funext Chunk.physical_eq
  simp [validate, WellFormed, values, written, chunks, Structs.read_eq,
    Chunk.check_iff, Mask.check_iff, Structs.check_iff, and_assoc]

private def compareColumns (t : Trace) (input kept : List Row) (out : List Child) : Bool :=
  t.validate && decide (t.flags = t.target) &&
  decide (t.selected = keep t.flags ((number t.groups).map Prod.fst)) &&
  decide (kept = keep t.flags input) &&
  decide (t.owners = (t.selected.zip kept).flatMap slots) &&
  decide (out = kept.flatMap (·.getD []))

def check (t : Trace) : Bool :=
  t.compareColumns (t.source.flatMap Chunk.physical) t.values t.written

/-- Use the equivalent sequential field decoder during kernel replay.
    The public acceptance statement still uses the physical reader. -/
def replay (t : Trace) : Bool :=
  t.compareColumns (t.source.flatMap Chunk.logical) (t.filtered.flatMap Chunk.logical)
    (t.flat.flatMap Structs.logical)

theorem check_replay (t : Trace) : t.check = t.replay := by
  have chunks : Chunk.physical = Chunk.logical := funext Chunk.physical_eq
  simp [check, replay, values, written, chunks, Structs.read_eq]

def expected (t : Trace) := reference t.query t.groups (t.source.flatMap Chunk.logical)
def rows (t : Trace) := t.selected.zip (t.filtered.flatMap Chunk.logical)
def delivered (t : Trace) := t.owners.zip (t.flat.flatMap Structs.logical)

end Trace

/-- Zips in this statement cannot discard an unpaired tag or value.
    Ordered equalities include multiplicity. The lookup law additionally
    supports queries by original coordinates without consulting any mask,
    filtered output, chunk boundary or counter. -/
structure Writeback (t : Trace) : Prop where
  buffers : t.WellFormed
  predicate : t.flags = t.target
  nested : t.rows = t.expected
  flat : t.delivered = t.expected.flatMap expand
  origin : ∀ a k x, ((a, k), x) ∈ t.delivered ↔
    ∃ xs ts children, t.groups[a.group]? = some xs ∧ xs[a.row]? = some (some ts) ∧
      a.file = base t.groups a.group + a.row ∧ ts < t.query.beforeUs ∧
      ts % 86400000000 = t.query.atUs ∧
      (t.source.flatMap Chunk.logical)[a.file]? = some (some children) ∧ children[k]? = some x

private theorem filter_parts (q : Query) (ps : List (Origin × Stamp)) (xs : List Row)
    (len : ps.length = xs.length) :
    let pairs := (ps.zip xs).filterMap fun p =>
      if q.eval p.1.2 = some true then some (p.1.1, p.2) else none
    let flags := ps.map fun p => q.eval p.2
    pairs.map Prod.fst = keep flags (ps.map Prod.fst) ∧ pairs.map Prod.snd = keep flags xs := by
  induction ps generalizing xs with
  | nil => simp [keep]
  | cons p ps ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      have tail := ih xs (by simpa using len)
      unfold keep at *
      by_cases h : q.eval p.2 = some true <;> simp [h, tail.1, tail.2]

private theorem expand_parts (es : List Entry) :
    (es.flatMap expand).map Prod.fst = es.flatMap slots ∧
    (es.flatMap expand).map Prod.snd = (es.map Prod.snd).flatMap (·.getD []) := by
  have ids (e : Entry) : (expand e).map Prod.fst = slots e := by
    rw [expand, slots, List.range_eq_range', ← List.zipIdx_map_snd]
    simp only [List.map_map, Function.comp_def]
  have children (e : Entry) : (expand e).map Prod.snd = e.2.getD [] := by
    rw [expand, List.map_map]
    exact List.zipIdx_map_fst _ _
  simp only [List.map_flatMap, ids, children, List.flatMap_map, and_self]

private theorem stages (t : Trace) :
    t.check = true ↔ t.WellFormed ∧ t.flags = t.target ∧
      t.selected = keep t.flags ((number t.groups).map Prod.fst) ∧
      t.filtered.flatMap Chunk.logical = keep t.flags (t.source.flatMap Chunk.logical) ∧
      t.owners = t.rows.flatMap slots ∧
      t.flat.flatMap Structs.logical = (t.filtered.flatMap Chunk.logical).flatMap (·.getD []) := by
  simp [Trace.check_replay, Trace.replay, Trace.compareColumns, Trace.validate_iff, Trace.rows, and_assoc]

/-- No correctness of the filter, parent-index kernel or Arrow writer is assumed. -/
theorem sound {t : Trace} (checked : t.check = true) : Writeback t := by
  obtain ⟨wf, pred, ids, nested, owners, written⟩ := (stages t).mp checked
  rw [pred] at ids nested
  have parts := filter_parts t.query (number t.groups) (t.source.flatMap Chunk.logical)
    wf.2.2.2.2.1
  have rows : t.rows = t.expected :=
    (List.zip_of_prod (parts.1.trans ids.symm) (parts.2.trans nested.symm)).symm
  have values : t.expected.map Prod.snd = t.filtered.flatMap Chunk.logical :=
    parts.2.trans nested.symm
  obtain ⟨positions, children⟩ := expand_parts t.expected
  rw [rows] at owners
  rw [values] at children
  have flat : t.delivered = t.expected.flatMap expand :=
    (List.zip_of_prod (positions.trans owners.symm) (children.trans written.symm)).symm
  refine ⟨wf, pred, rows, flat, ?_⟩
  rw [flat]
  exact origin_iff t.query t.groups (t.source.flatMap Chunk.logical)

/-- Completeness matters for a signed refusal. In this model a failed
    physical check rules out the full logical contract on this exact trace. -/
theorem complete {t : Trace} (h : Writeback t) : t.check = true := by
  apply (stages t).mpr
  obtain ⟨_, _, _, _, size, parents, leaves⟩ := h.buffers
  have parts := filter_parts t.query (number t.groups) (t.source.flatMap Chunk.logical) size
  have ids : t.expected.map Prod.fst = t.selected := by
    rw [← h.nested, Trace.rows, List.map_fst_zip (Nat.le_of_eq parents)]
  have nested : t.expected.map Prod.snd = t.filtered.flatMap Chunk.logical := by
    rw [← h.nested, Trace.rows, List.map_snd_zip (Nat.le_of_eq parents.symm)]
  have owners : (t.expected.flatMap expand).map Prod.fst = t.owners := by
    rw [← h.flat, Trace.delivered, List.map_fst_zip (Nat.le_of_eq leaves)]
  have written : (t.expected.flatMap expand).map Prod.snd = t.flat.flatMap Structs.logical := by
    rw [← h.flat, Trace.delivered, List.map_snd_zip (Nat.le_of_eq leaves.symm)]
  obtain ⟨positions, children⟩ := expand_parts t.expected
  rw [nested] at children
  rw [h.predicate, h.nested]
  exact ⟨h.buffers, rfl, ids.symm.trans parts.1, nested.symm.trans parts.2,
    owners.symm.trans positions, written.symm.trans children⟩

theorem check_iff (t : Trace) : t.check = true ↔ Writeback t := ⟨sound, complete⟩

theorem refused {t : Trace} (h : t.check = false) : ¬Writeback t :=
  fun ok => Bool.false_ne_true (h.symm.trans (complete ok))

theorem Writeback.functional {t : Trace} (h : Writeback t) {a : Origin} {k : Nat} {x y : Child}
    (hx : ((a, k), x) ∈ t.delivered) (hy : ((a, k), y) ∈ t.delivered) : x = y := by
  obtain ⟨_, _, _, _, _, _, _, _, row, left⟩ := (h.origin _ _ _).mp hx
  obtain ⟨_, _, _, _, _, _, _, _, same, right⟩ := (h.origin _ _ _).mp hy
  cases row.symm.trans same
  exact Option.some.inj (left.symm.trans right)

/-- Every flattened write advances either the global file row or the
    slot inside that same parent. Equal payloads cannot defeat this order. -/
theorem Writeback.order {t : Trace} (h : Writeback t) :
    t.owners.Pairwise (fun a b => a.1.file < b.1.file ∨ (a.1 = b.1 ∧ a.2 < b.2)) := by
  have owners := ((stages t).mp (complete h)).2.2.2.2.1
  rw [owners, h.nested, List.pairwise_flatMap]
  constructor
  · intro e _
    rw [slots, List.pairwise_map, List.pairwise_iff_getElem]
    intro i j _ _ lt
    exact .inr ⟨rfl, by simpa using lt⟩
  · apply (reference_order _ _ _).imp
    intro a b lt x hx y hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact .inl lt

theorem Writeback.once {t : Trace} (h : Writeback t) : t.owners.Nodup := by
  apply h.order.imp
  rintro a b lt rfl
  rcases lt with row | ⟨_, slot⟩
  · exact Nat.lt_irrefl _ row
  · exact Nat.lt_irrefl _ slot

theorem Writeback.owner_selected {t : Trace} (h : Writeback t) {p : Owner}
    (mem : p ∈ t.owners) : p.1 ∈ t.selected := by
  rw [((stages t).mp (complete h)).2.2.2.2.1] at mem
  obtain ⟨e, row, slot⟩ := List.mem_flatMap.mp mem
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp slot
  have tags : t.rows.map Prod.fst = t.selected :=
    List.map_fst_zip (Nat.le_of_eq h.buffers.2.2.2.2.2.1)
  rw [← tags]
  exact List.mem_map_of_mem row

theorem Writeback.selected_files {t : Trace} (h : Writeback t) :
    t.selected.map Origin.file = t.expected.map (fun p => p.1.file) := by
  have tags : t.rows.map Prod.fst = t.selected :=
    List.map_fst_zip (Nat.le_of_eq h.buffers.2.2.2.2.2.1)
  rw [← tags, h.nested, List.map_map]
  rfl

/-- The selected file positions can also be computed without the nested
    column. This is the interface to a separately verified file scan. -/
theorem Writeback.file_filter {t : Trace} (h : Writeback t) :
    t.selected.map Origin.file =
      ((t.groups.flatten.zipIdx.map Prod.swap).filter (fun p => t.query.eval p.2 == some true)).map Prod.fst := by
  have len := h.buffers.2.2.2.2.1
  rw [h.selected_files, Trace.expected, reference, ← number_file_stamps]
  generalize number t.groups = ps at len ⊢
  generalize t.source.flatMap Chunk.logical = xs at len ⊢
  induction ps generalizing xs with
  | nil => simp
  | cons p ps ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      have tail := ih xs (by simpa using len)
      by_cases same : t.query.eval p.2 = some true <;> simp [same, tail]

end Arrow.Nested

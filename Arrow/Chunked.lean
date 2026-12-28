import Arrow.NullCount

/-! Fuse a global plan once, then distribute the resulting interval across
    record batches without concatenating, decoding, or copying their payloads. -/

namespace Arrow

/-- Slicing a logical list by a plan is the same as selecting one fused window. -/
theorem Plan.project {α : Type} (steps : Plan) (xs : List α) (w : Window) :
    (xs.drop (steps.window w).offset).take (steps.window w).length =
      steps.logical ((xs.drop w.offset).take w.length) := by
  induction steps generalizing w with
  | nil => rfl
  | cons r steps ih =>
    let sub := w.slice r.start r.count
    change (xs.drop (Plan.window steps sub).offset).take (Plan.window steps sub).length =
      Plan.logical steps ((((xs.drop w.offset).take w.length).drop r.start).take r.count)
    rw [ih]
    apply congrArg (Plan.logical steps)
    simp only [sub, Window.slice, List.drop_take, List.drop_drop, List.take_take]
    by_cases h : r.start ≤ w.length
    · rw [Nat.min_eq_left h]
    · simp [show w.length - r.start = 0 by omega]

/-- One checked view per input chunk, in the original order. -/
structure Chunked where
  parts : List Checked

namespace Chunked

def length (cs : Chunked) : Nat :=
  (cs.parts.map fun c => c.view.window.length).sum

/-- Arrow's storage null count, including only null indices for dictionaries. -/
def encodedNullCount (cs : Chunked) : Nat :=
  (cs.parts.map Checked.encodedNullCount).sum

/-- Nulls in the decoded result. -/
def nullCount (cs : Chunked) : Nat :=
  (cs.parts.map Checked.nullCount).sum

def decode (cs : Chunked) : List Cell :=
  cs.parts.flatMap Checked.decode

def logical (cs : Chunked) : List Cell :=
  cs.parts.flatMap fun c => c.view.column.logical c.view.window

def storage (cs : Chunked) : List Column :=
  cs.parts.map fun c => c.view.column

/-- Consume the portion of a global interval belonging to the first chunk.
    Keep a zero-length descriptor for every skipped chunk to preserve indices. -/
private def distribute (w : Window) : List Checked → List Checked
  | [] => []
  | c :: tail =>
    let n := c.view.window.length
    c.slice [⟨w.offset, w.length⟩] ::
      distribute ⟨w.offset - n, w.length - (n - w.offset)⟩ tail

def selection (cs : Chunked) (steps : Plan) : Window :=
  steps.window ⟨0, cs.length⟩

def slice (cs : Chunked) (steps : Plan) : Chunked :=
  ⟨distribute (cs.selection steps) cs.parts⟩

theorem length_decode (cs : Chunked) : cs.decode.length = cs.length := by
  simp [decode, length, List.length_flatMap]

theorem nullCount_decode (cs : Chunked) : cs.nullCount = cs.decode.countP Cell.isNull := by
  simp [decode, nullCount, List.countP_flatMap, Function.comp_def, ← Checked.nullCount_eq]

theorem decode_eq_logical (cs : Chunked) : cs.decode = cs.logical := by
  unfold logical decode
  congr 1
  funext c
  exact Column.collect_eq_logical c.wf

private theorem single (c : Checked) (w : Window) :
    (c.slice [⟨w.offset, w.length⟩]).decode = (c.decode.drop w.offset).take w.length :=
  Window.collect_slice c.view.window c.view.column.row w.offset w.length

private theorem distribute_decode (w : Window) (parts : List Checked) :
    (distribute w parts).flatMap Checked.decode =
      ((parts.flatMap Checked.decode).drop w.offset).take w.length := by
  induction parts generalizing w with
  | nil => simp [distribute]
  | cons c tail ih =>
    rw [distribute, List.flatMap_cons, List.flatMap_cons, List.drop_append, List.take_append,
      List.length_drop, Checked.length_decode, ih]
    rw [single c w]

/-- Preserve every physical column, in order, including empty chunks. -/
theorem same_storage (cs : Chunked) (steps : Plan) :
    (cs.slice steps).storage = cs.storage := by
  suffices h : ∀ w parts, (distribute w parts).map (fun c => c.view.column) =
      parts.map (fun c => c.view.column) from h _ _
  intro w parts
  induction parts generalizing w with
  | nil => rfl
  | cons c tail ih =>
    simp only [distribute, List.map_cons, Checked.same_storage, ih]

theorem slice_correct (cs : Chunked) (steps : Plan) :
    (cs.slice steps).decode = steps.logical cs.logical := by
  change (distribute (steps.window ⟨0, cs.length⟩) cs.parts).flatMap Checked.decode = _
  rw [distribute_decode, Plan.project]
  change steps.logical ((cs.decode.drop 0).take cs.length) = _
  rw [List.drop_zero, ← cs.length_decode, List.take_length, cs.decode_eq_logical]

theorem slice_length (cs : Chunked) (steps : Plan) :
    (cs.slice steps).length = (steps.logical cs.logical).length := by
  rw [← length_decode, slice_correct]

theorem selection_length (cs : Chunked) (steps : Plan) :
    (cs.slice steps).length = (cs.selection steps).length := by
  rw [← length_decode]
  change ((distribute (cs.selection steps) cs.parts).flatMap Checked.decode).length = _
  rw [distribute_decode, List.length_take, List.length_drop]
  have h : (cs.selection steps).stop ≤ cs.length := by
    simpa [selection, Window.stop] using (steps.inside ⟨0, cs.length⟩).2
  change min _ (cs.decode.length - _) = _
  rw [length_decode]
  unfold Window.stop at h
  omega

theorem slice_nullCount (cs : Chunked) (steps : Plan) :
    (cs.slice steps).nullCount = (steps.logical cs.logical).countP Cell.isNull := by
  rw [nullCount_decode, slice_correct]

/-- A file rewrite may change record batch boundaries. If the logical data
    stays the same, slicing and counting nulls is insensitive to the split. -/
theorem rechunk_invariant {a b : Chunked} (equalRows : a.logical = b.logical) (steps : Plan) :
    (a.slice steps).decode = (b.slice steps).decode ∧
    (a.slice steps).nullCount = (b.slice steps).nullCount := by
  rw [slice_correct, slice_correct, slice_nullCount, slice_nullCount, equalRows]
  exact ⟨rfl, rfl⟩

end Chunked
end Arrow

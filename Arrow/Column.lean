import Arrow.Segments

/-! Physical column trees. A List node stores its child's own window, which may
    have a nonzero offset unrelated to the parent's offset. -/

namespace Arrow

inductive Column where
  | binary (segments : Segments) (data : ByteArray)
  | list (segments : Segments) (childWindow : Window) (child : Column)
  | boolean (validity : Bitmap) (data : ByteArray)
  | integer (validity : Bitmap) (width : WordWidth) (signed : Bool) (data : ByteArray)

inductive Cell where
  | null
  | binary (bytes : List UInt8)
  | list (children : List Cell)
  | boolean (value : Bool)
  | integer (value : Int)
  deriving Repr

/-- The two offset words and every addressed item in their half-open interval fit. -/
def Segments.Addressable (s : Segments) (cap i : Nat) : Prop :=
  (∀ b, s.validity = some b → i / 8 < b.size) ∧
  (∀ j, j = i ∨ j = i + 1 → ∀ k, k < s.width.word.bytes →
    j * s.width.word.bytes + k < s.offsets.size) ∧
  (s.span i).stop = s.boundary (i + 1) ∧
  (s.span i).stop ≤ cap

theorem Segments.WellFormed.addressable {s : Segments} {cap : Nat} {w : Window}
    (h : s.WellFormed cap w) {i : Nat} (hi : w.Contains i) : s.Addressable cap i := by
  refine ⟨fun _ hb => h.1.address hb hi, ?_, h.span_stop hi, h.span_bound hi⟩
  intro j hj k hk
  have lt := hi.2
  exact h.offset_address (by omega) hk

namespace Column

/-- Declarative layout condition on the entire visible view and each declared child. -/
def WellFormed : Column → Window → Prop
  | .binary s data, w => s.WellFormed data.size w
  | .list s cw child, w => s.WellFormed cw.length w ∧ child.WellFormed cw
  | .boolean b data, w => b.Covers w ∧ w.stop ≤ data.size * 8
  | .integer b width _ data, w => b.Covers w ∧ w.stop * width.bytes ≤ data.size

/-- Runs on the original buffers. No values or hidden slots need to be decoded. -/
def validate : Column → Window → Option Fault
  | .binary s data, w => s.validate data.size w
  | .list s cw child, w =>
    match s.validate cw.length w with
    | some f => some f
    | none => (child.validate cw).map .child
  | .boolean b data, w =>
    if b.check w then
      if w.stop ≤ data.size * 8 then none else some (.shortBits w.stop data.size)
    else some (.shortValidity w.stop)
  | .integer b width _ data, w =>
    if b.check w then
      let needed := w.stop * width.bytes
      if needed ≤ data.size then none else some (.shortValues needed data.size)
    else some (.shortValidity w.stop)

theorem validate_iff (c : Column) (w : Window) :
    c.validate w = none ↔ c.WellFormed w := by
  induction c generalizing w with
  | binary s data => exact Segments.validate_iff s data.size w
  | list s cw child ih =>
    simp only [validate, WellFormed, ← Segments.validate_iff]
    cases s.validate cw.length w <;> simp [ih]
  | boolean b data =>
    simp only [validate, WellFormed, ← Bitmap.check_iff]
    cases b.check w <;> simp
  | integer b width signed data =>
    simp only [validate, WellFormed, ← Bitmap.check_iff]
    cases b.check w <;> simp

theorem WellFormed.inside {c : Column} {v w : Window}
    (h : c.WellFormed w) (sub : v.Inside w) : c.WellFormed v := by
  cases c <;> simp only [WellFormed] at h ⊢
  · exact h.inside sub
  · exact ⟨h.1.inside sub, h.2⟩
  · exact ⟨h.1.inside sub, Nat.le_trans sub.2 h.2⟩
  · exact ⟨h.1.inside sub, Nat.le_trans (Nat.mul_le_mul_right _ sub.2) h.2⟩

/-- Addresses for the complete tree of a slot, even when the slot itself is null. -/
def Addressable : Column → Nat → Prop
  | .binary s data, i => s.Addressable data.size i
  | .list s cw child, i =>
    s.Addressable cw.length i ∧
      ∀ j, (s.span i).Contains j → child.Addressable (cw.offset + j)
  | .boolean b data, i =>
    (∀ d, b = some d → i / 8 < d.size) ∧ i / 8 < data.size
  | .integer b width _ data, i =>
    (∀ d, b = some d → i / 8 < d.size) ∧
      ∀ k, k < width.bytes → i * width.bytes + k < data.size

theorem WellFormed.addressable {c : Column} {w : Window} (h : c.WellFormed w)
    {i : Nat} (hi : w.Contains i) : c.Addressable i := by
  induction c generalizing w i with
  | binary s data => exact Segments.WellFormed.addressable h hi
  | list s cw child ih =>
    rw [WellFormed] at h
    refine ⟨h.1.addressable hi, fun j hj => ih h.2 ?_⟩
    have bound := Nat.lt_of_lt_of_le hj.2 (h.1.span_bound hi)
    simp only [Window.Contains, Window.stop]
    omega
  | boolean b data =>
    rw [WellFormed] at h
    exact ⟨fun _ hb => h.1.address hb hi,
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).mpr (Nat.lt_of_lt_of_le hi.2 h.2)⟩
  | integer b width signed data =>
    rw [WellFormed] at h
    exact ⟨fun _ hb => h.1.address hb hi, fun _ hk => width.address h.2 hi hk⟩

/-- Executable reader. For lists, descend only into the child's referenced slice.
    Nulls suppress the entire subtree, including nonempty masked spans. -/
def row : Column → Nat → Cell
  | .binary s data, i =>
    if s.validity.valid i then .binary ((s.span i).collect (Window.byte data)) else .null
  | .list s cw child, i =>
    if s.validity.valid i then
      let span := s.span i
      .list ((cw.slice span.offset span.length).collect child.row)
    else .null
  | .boolean b data, i => if b.valid i then .boolean (bitAt data i) else .null
  | .integer b width signed data, i =>
    if b.valid i then .integer (width.value signed data i) else .null

/-- Reference semantics: take sublists of a fully materialized byte buffer or child.
    This function is used in the proof, not by the executable. -/
def logical : Column → Window → List Cell
  | .binary s data, w =>
    w.collect fun i =>
      if s.validity.valid i then
        let span := s.span i
        .binary ((data.data.toList.drop span.offset).take span.length)
      else .null
  | .list s cw child, w =>
    let values := child.logical cw
    w.collect fun i =>
      if s.validity.valid i then
        let span := s.span i
        .list ((values.drop span.offset).take span.length)
      else .null
  | .boolean b data, w =>
    w.collect fun i => if b.valid i then .boolean (bitAt data i) else .null
  | .integer b width signed data, w =>
    w.collect fun i =>
      if b.valid i then .integer (width.value signed data i) else .null

/-- Physical indexing refines logical materialization at every nesting depth. -/
theorem collect_eq_logical {c : Column} {w : Window} (h : c.WellFormed w) :
    w.collect c.row = c.logical w := by
  induction c generalizing w with
  | binary s data =>
    rw [WellFormed] at h
    rw [logical]
    apply Window.collect_congr
    intro i hi
    simp only [row, Window.collect_bytes _ _ (h.span_bound hi)]
  | list s cw child ih =>
    rw [WellFormed] at h
    rw [logical]
    apply Window.collect_congr
    intro i _
    simp only [row, Window.collect_slice, ih h.2]
  | boolean => rfl
  | integer => rfl

/-- A null list slot reveals nothing about the child values. -/
theorem hidden_child (s : Segments) (cw : Window) (a b : Column) (i : Nat)
    (masked : s.validity.valid i = false) :
    (Column.list s cw a).row i = (Column.list s cw b).row i := by
  simp [row, masked]

theorem hidden_payload (s : Segments) (a b : ByteArray) (i : Nat)
    (masked : s.validity.valid i = false) :
    (Column.binary s a).row i = (Column.binary s b).row i := by
  simp [row, masked]

end Column
end Arrow

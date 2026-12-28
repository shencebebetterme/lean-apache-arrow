import Arrow.Segments
import Arrow.Dictionary

/-! Physical column trees. A List node stores its child's own window, which may
    have a nonzero offset unrelated to the parent's offset. Dictionary keys
    are relative to the separate dictionary window. -/

namespace Arrow

inductive Column where
  | binary (segments : Segments) (data : ByteArray)
  | list (segments : Segments) (childWindow : Window) (child : Column)
  | dictionary (keys : DictionaryIndices) (dictionaryWindow : Window) (values : Column)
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

/-- Materialized reference lookup. An out-of-range fallback is unreachable
    on valid indices after validation, including for sliced dictionaries. -/
def DictionaryIndices.lookup (keys : DictionaryIndices) (values : List Cell) (i : Nat) : Cell :=
  if keys.validity.valid i then values[keys.slot i]?.getD .null else .null

namespace Column

/-- Declarative layout condition on the entire visible view and each declared child. -/
def WellFormed : Column → Window → Prop
  | .binary s data, w => s.WellFormed data.size w
  | .list s cw child, w => s.WellFormed cw.length w ∧ child.WellFormed cw
  | .dictionary keys dw values, w => keys.WellFormed dw.length w ∧ values.WellFormed dw
  | .boolean b data, w => b.Covers w ∧ w.stop ≤ data.size * 8
  | .integer b width _ data, w => b.Covers w ∧ w.stop * width.bytes ≤ data.size

/-- Uses the original buffers. Checks valid keys without decoding dictionary payloads. -/
def validate : Column → Window → Option Fault
  | .binary s data, w => s.validate data.size w
  | .list s cw child, w =>
    match s.validate cw.length w with
    | some f => some f
    | none => (child.validate cw).map .child
  | .dictionary keys dw values, w =>
    match keys.validate dw.length w with
    | some f => some f
    | none => (values.validate dw).map .dictionary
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
  | dictionary keys dw values ih =>
    simp only [validate, WellFormed, ← DictionaryIndices.validate_iff]
    cases keys.validate dw.length w <;> simp [ih]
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
  · exact ⟨h.1.inside sub, h.2⟩
  · exact ⟨h.1.inside sub, Nat.le_trans sub.2 h.2⟩
  · exact ⟨h.1.inside sub, Nat.le_trans (Nat.mul_le_mul_right _ sub.2) h.2⟩

/-- Addresses for each slot. A null index has no dictionary target. -/
def Addressable : Column → Nat → Prop
  | .binary s data, i => s.Addressable data.size i
  | .list s cw child, i =>
    s.Addressable cw.length i ∧
      ∀ j, (s.span i).Contains j → child.Addressable (cw.offset + j)
  | .dictionary keys dw values, i =>
    (∀ d, keys.validity = some d → i / 8 < d.size) ∧
    (∀ k, k < keys.width.bytes → i * keys.width.bytes + k < keys.data.size) ∧
    (keys.validity.valid i = true → 0 ≤ keys.value i ∧
      dw.Contains (dw.offset + keys.slot i) ∧ values.Addressable (dw.offset + keys.slot i))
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
  | dictionary keys dw values ih =>
    rw [WellFormed] at h
    refine ⟨fun _ hb => h.1.1.address hb hi,
      fun _ hk => keys.width.address h.1.2.1 hi hk, fun valid => ?_⟩
    obtain ⟨sign, target⟩ := h.1.target hi valid
    exact ⟨sign, target, ih h.2 target⟩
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
  | .dictionary keys dw values, i =>
    if keys.validity.valid i then values.row (dw.offset + keys.slot i) else .null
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
  | .dictionary keys dw values, w =>
    w.collect (keys.lookup (values.logical dw))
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
  | dictionary keys dw values ih =>
    rw [WellFormed] at h
    rw [logical, ← ih h.2]
    apply Window.collect_congr
    intro i hi
    simp only [row, DictionaryIndices.lookup]
    split
    · rename_i valid
      have bound : keys.slot i < (dw.collect values.row).length := by
        rw [Window.length_collect]
        exact (h.1.2.2 i hi valid).2
      rw [List.getElem?_eq_getElem bound, Window.getElem_collect]
      rfl
    · rfl
  | boolean => rfl
  | integer => rfl

/-- A valid index targets exactly the stated materialized value. In particular
    the default for an out-of-range reference lookup is never needed. -/
theorem dictionary_lookup {keys : DictionaryIndices} {dw w : Window} {values : Column}
    (h : (Column.dictionary keys dw values).WellFormed w)
    {i : Nat} (hi : w.Contains i) (valid : keys.validity.valid i = true) :
    (values.logical dw)[keys.slot i]? = some ((.dictionary keys dw values : Column).row i) := by
  rw [WellFormed] at h
  have bound : keys.slot i < (dw.collect values.row).length := by
    rw [Window.length_collect]
    exact (h.1.2.2 i hi valid).2
  rw [← collect_eq_logical h.2, List.getElem?_eq_getElem bound, Window.getElem_collect, row,
    ite_eq_left valid]

theorem null_index (keys : DictionaryIndices) (dw : Window) (values : Column)
    (i : Nat) (masked : keys.validity.valid i = false) :
    (Column.dictionary keys dw values).row i = .null := by
  simp [row, masked]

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

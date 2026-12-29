import Arrow.Column

/-!
Physical views used in the nested filter and writeback check.

A null list may hide a nonempty span. A null struct may hide a valid field.
A present struct with a null field is a third, observable state. In particular,
flattening the struct by itself cannot recover this distinction.
-/

namespace Arrow.Nested

abbrev Child := Option (Option Int)
abbrev Row := Option (List Child)

/-- PyArrow's StructArray.field returns an already sliced field. Its offset
    may exceed the struct offset if the field itself came from a slice. -/
structure Structs where
  window : Window
  present : Bitmap
  fieldOffset : Nat
  fieldPresent : Bitmap
  data : ByteArray

namespace Structs

def fieldWindow (s : Structs) : Window := ⟨s.fieldOffset, s.window.length⟩

def WellFormed (s : Structs) : Prop :=
  s.window.offset ≤ s.fieldOffset ∧ s.present.Covers s.window ∧
  s.fieldPresent.Covers s.fieldWindow ∧ s.fieldWindow.stop * WordWidth.w16.bytes ≤ s.data.size

def check (s : Structs) : Bool :=
  decide (s.window.offset ≤ s.fieldOffset) && s.present.check s.window &&
  s.fieldPresent.check s.fieldWindow && decide (s.fieldWindow.stop * WordWidth.w16.bytes ≤ s.data.size)

theorem check_iff (s : Structs) : s.check = true ↔ s.WellFormed := by
  simp [check, WellFormed, Bitmap.check_iff, and_assoc]

def field (s : Structs) (i : Nat) : Option Int :=
  if s.fieldPresent.valid i then some (WordWidth.w16.value true s.data i) else none

def mask (valid : Bool) (x : Option Int) : Child :=
  if valid then some x else none

/-- Read from a physical struct slot. -/
def read (s : Structs) (i : Nat) : Child :=
  mask (s.present.valid i) (s.field (s.fieldOffset + (i - s.window.offset)))

/-- Kernel replay follows a cursor through the value bytes. Direct array
    access to each word separately is expensive in kernel reduction. -/
private def nextWord (bytes : List UInt8) : Int :=
  let lo := bytes[0]?.getD 0
  let hi := bytes[1]?.getD 0
  let x := lo.toNat + 256 * hi.toNat
  if WordWidth.w16.signBit ≤ x then (x : Int) - (256 ^ WordWidth.w16.bytes : Nat) else x

private theorem nextWord_eq (data : ByteArray) (i : Nat) :
    nextWord (data.data.toList.drop (i * 2)) = WordWidth.w16.value true data i := by
  simp [nextWord, WordWidth.value, WordWidth.bytes, loadLE, Window.byte]
  rfl

private def fields (present : Bitmap) (bytes : List UInt8) (i : Nat) : Nat → List (Option Int)
  | 0 => []
  | n+1 => (if present.valid i then some (nextWord bytes) else none) ::
    fields present (bytes.drop 2) (i+1) n

private theorem fields_eq (s : Structs) (i n : Nat) :
    fields s.fieldPresent (s.data.data.toList.drop (i * 2)) i n =
      (Window.mk i n).collect s.field := by
  induction n generalizing i with
  | zero => simp [Window.collect, fields]
  | succ n ih =>
    rw [fields, nextWord_eq, List.drop_drop, ← Nat.succ_mul, ih]
    simp only [Window.collect, List.range'_succ, List.map_cons, field]

/-- Materialize each view independently and combine the two validity levels by rank. -/
def logical (s : Structs) : List Child :=
  List.zipWith mask (s.window.collect s.present.valid)
    (fields s.fieldPresent (s.data.data.toList.drop (s.fieldOffset * 2)) s.fieldOffset s.window.length)

theorem read_eq (s : Structs) : s.window.collect s.read = s.logical := by
  rw [logical, fields_eq]
  apply List.ext_getElem
  · simp
  intro i _ _
  rw [Window.getElem_collect, List.getElem_zipWith, Window.getElem_collect, Window.getElem_collect]
  simp [read]

theorem addressable {s : Structs} (h : s.WellFormed) {i : Nat} (hi : s.window.Contains i) :
    let j := s.fieldOffset + (i - s.window.offset)
    (∀ b, s.present = some b → i / 8 < b.size) ∧
    (∀ b, s.fieldPresent = some b → j / 8 < b.size) ∧
    ∀ k, k < 2 → j * 2 + k < s.data.size := by
  have hw : s.fieldWindow.Contains (s.fieldOffset + (i - s.window.offset)) := by
    simp only [Window.Contains, Window.stop, fieldWindow] at *
    omega
  exact ⟨fun _ hb => h.2.1.address hb hi, fun _ hb => h.2.2.1.address hb hw,
    fun _ hk => WordWidth.w16.address h.2.2.2 hw hk⟩

theorem masked {s : Structs} {i : Nat} (h : s.present.valid i = false) :
    s.read i = none := by simp [read, mask, h]

end Structs

/-- Ordinary List with signed 32-bit offsets, relative to the child view. -/
structure Chunk where
  window : Window
  present : Bitmap
  offsets : ByteArray
  child : Structs

namespace Chunk

def segments (c : Chunk) : Segments := ⟨c.present, .i32, c.offsets⟩

def WellFormed (c : Chunk) : Prop :=
  c.segments.WellFormed c.child.window.length c.window ∧ c.child.WellFormed

def check (c : Chunk) : Bool :=
  (c.segments.validate c.child.window.length c.window).isNone && c.child.check

theorem check_iff (c : Chunk) : c.check = true ↔ c.WellFormed := by
  simp [check, WellFormed, Structs.check_iff, Segments.validate_iff]

/-- Descend only into referenced, non-masked spans. -/
def read (c : Chunk) (i : Nat) : Row :=
  if c.present.valid i then
    let w := c.segments.span i
    some ((c.child.window.slice w.offset w.length).collect c.child.read)
  else none

def physical (c : Chunk) : List Row := c.window.collect c.read

/-- Independent reference uses sublists of the fully materialized struct column. -/
def logical (c : Chunk) : List Row :=
  let values := c.child.logical
  c.window.collect fun i =>
    if c.present.valid i then
      let w := c.segments.span i
      some ((values.drop w.offset).take w.length)
    else none

theorem physical_eq (c : Chunk) : c.physical = c.logical := by
  unfold physical logical
  apply Window.collect_congr
  intro i _
  simp only [read, Window.collect_slice, Structs.read_eq]

theorem addressable {c : Chunk} (h : c.WellFormed) {i : Nat} (hi : c.window.Contains i) :
    c.segments.Addressable c.child.window.length i ∧
    ∀ j, (c.segments.span i).Contains j →
      let k := c.child.window.offset + j
      let f := c.child.fieldOffset + j
      (∀ b, c.child.present = some b → k / 8 < b.size) ∧
      (∀ b, c.child.fieldPresent = some b → f / 8 < b.size) ∧
      ∀ a, a < 2 → f * 2 + a < c.child.data.size := by
  refine ⟨h.1.addressable hi, fun j hj => ?_⟩
  have bound := Nat.lt_of_lt_of_le hj.2 (h.1.span_bound hi)
  have hw : c.child.window.Contains (c.child.window.offset + j) :=
    ⟨Nat.le_add_right _ _, Nat.add_lt_add_left bound _⟩
  simpa using Structs.addressable h.2 hw

theorem masked {c : Chunk} {i : Nat} (h : c.present.valid i = false) :
    c.read i = none := by simp [read, h]

end Chunk

/-- Nullable Boolean arrays can be sliced and chunked independently of the data. -/
structure Mask where
  window : Window
  present : Bitmap
  bits : ByteArray

namespace Mask

def WellFormed (m : Mask) : Prop :=
  m.present.Covers m.window ∧ m.window.stop ≤ m.bits.size * 8

def check (m : Mask) : Bool :=
  m.present.check m.window && decide (m.window.stop ≤ m.bits.size * 8)

theorem check_iff (m : Mask) : m.check = true ↔ m.WellFormed := by
  simp [check, WellFormed, Bitmap.check_iff]

def read (m : Mask) : List (Option Bool) :=
  m.window.collect fun i => if m.present.valid i then some (bitAt m.bits i) else none

theorem addressable {m : Mask} (h : m.WellFormed) {i : Nat} (hi : m.window.Contains i) :
    (∀ b, m.present = some b → i / 8 < b.size) ∧ i / 8 < m.bits.size :=
  ⟨fun _ hb => h.1.address hb hi,
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).mpr (Nat.lt_of_lt_of_le hi.2 h.2)⟩

end Mask
end Arrow.Nested

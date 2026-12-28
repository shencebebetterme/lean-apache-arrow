import Arrow.View

/-! A dictionary has two null counts. Arrow storage metadata counts only null
    indices. Decoded results can also contain nulls from dictionary entries. -/

namespace Arrow

def Column.validity : Column → Bitmap
  | .binary s _ | .list s _ _ => s.validity
  | .boolean b _ | .integer b _ _ _ => b
  | .dictionary keys _ _ => keys.validity

def Column.isDictionary : Column → Bool
  | .dictionary _ _ _ => true
  | _ => false

def Column.decodedValid : Column → Nat → Bool
  | .dictionary keys dw values, i =>
    keys.validity.valid i && values.decodedValid (dw.offset + keys.slot i)
  | c, i => c.validity.valid i

def Cell.isNull : Cell → Bool
  | .null => true
  | _ => false

theorem Column.row_isNull (c : Column) (i : Nat) :
    (c.row i).isNull = !c.decodedValid i := by
  induction c generalizing i with
  | dictionary keys dw values ih =>
    cases h : keys.validity.valid i
    · simp [row, decodedValid, h, Cell.isNull]
    · simpa [row, decodedValid, h] using ih (dw.offset + keys.slot i)
  | _ => simp only [row, decodedValid, validity]; split <;> simp_all [Cell.isNull]

/-- A valid key pointing at a null entry contributes a decoded null,
    independently of the physical validity bit for the index. -/
theorem Column.dictionary_null_iff (keys : DictionaryIndices) (dw : Window)
    (values : Column) (i : Nat) :
    (Column.dictionary keys dw values).row i = .null ↔
      keys.validity.valid i = false ∨ values.row (dw.offset + keys.slot i) = .null := by
  cases h : keys.validity.valid i <;> simp [row, h]

private def countUnset (valid : Nat → Bool) (i acc : Nat) : Nat → Nat
  | 0 => acc
  | n + 1 => countUnset valid (i + 1) (if valid i then acc else acc + 1) n

private theorem countUnset_eq (valid : Nat → Bool) (i acc n : Nat) :
    countUnset valid i acc n =
    acc + (List.range' i n).countP (fun j => !valid j) := by
  induction n generalizing i acc with
  | zero => simp [countUnset]
  | succ n ih =>
    rw [countUnset, ih, List.range'_succ, List.countP_cons]
    cases valid i <;> simp <;> omega

/-- Count the parent bitmap alone. Omission gives the constant-time path. -/
def Checked.encodedNullCount (v : Checked) : Nat :=
  match v.view.column.validity with
  | none => 0
  | some data => countUnset (bitAt data) v.view.window.offset 0 v.view.window.length

theorem Checked.encodedNullCount_eq (v : Checked) :
    v.encodedNullCount =
      (List.range' v.view.window.offset v.view.window.length).countP
        (fun i => !v.view.column.validity.valid i) := by
  unfold encodedNullCount
  cases v.view.column.validity <;> simp [Bitmap.valid, countUnset_eq]

/-- Logical null count. Dictionary lookup requires valid keys and dictionary
    validity bits but does not decode strings or any other value payloads. -/
def Checked.nullCount (v : Checked) : Nat :=
  if v.view.column.isDictionary then
    countUnset v.view.column.decodedValid v.view.window.offset 0 v.view.window.length
  else v.encodedNullCount

theorem Checked.nullCount_eq (v : Checked) :
    v.nullCount = v.decode.countP Cell.isNull := by
  simp only [nullCount, decode, Window.collect, List.countP_map, Function.comp_def,
    Column.row_isNull, encodedNullCount_eq, countUnset_eq]
  cases v.view.column <;> simp [Column.isDictionary, Column.decodedValid]

/-- Dictionary entries can add decoded nulls but cannot make a null index valid. -/
theorem Checked.nullCount_split (v : Checked) :
    v.nullCount = v.encodedNullCount +
      (List.range' v.view.window.offset v.view.window.length).countP
        (fun i => v.view.column.validity.valid i && !v.view.column.decodedValid i) := by
  rw [nullCount_eq, encodedNullCount_eq]
  simp only [decode, Window.collect, List.countP_map, Function.comp_def, Column.row_isNull]
  generalize List.range' _ _ = slots
  induction slots with
  | nil => simp
  | cons i tail ih =>
    have parent : v.view.column.decodedValid i = true → v.view.column.validity.valid i = true := by
      cases v.view.column <;> simp [Column.decodedValid, Column.validity]
      exact fun h _ => h
    simp only [List.countP_cons]
    cases h : v.view.column.validity.valid i <;> cases g : v.view.column.decodedValid i <;>
      simp [h, g] at parent ⊢ <;> omega

theorem Checked.slice_nullCount (v : Checked) (steps : Plan) :
    (v.slice steps).nullCount =
    (steps.logical (v.view.column.logical v.view.window)).countP Cell.isNull := by
  rw [nullCount_eq, slice_correct]

end Arrow

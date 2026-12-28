import Arrow.View

/-! Counting nulls in a view does not require decoding a single value. -/

namespace Arrow

def Column.validity : Column → Bitmap
  | .binary s _ | .list s _ _ => s.validity
  | .boolean b _ | .integer b _ _ _ => b

def Cell.isNull : Cell → Bool
  | .null => true
  | _ => false

theorem Column.row_isNull (c : Column) (i : Nat) :
    (c.row i).isNull = !c.validity.valid i := by
  cases c <;> simp only [row, validity] <;> split <;> simp_all [Cell.isNull]

private def countUnset (data : ByteArray) (i acc : Nat) : Nat → Nat
  | 0 => acc
  | n + 1 => countUnset data (i + 1) (if bitAt data i then acc else acc + 1) n

private theorem countUnset_eq (data : ByteArray) (i acc n : Nat) :
    countUnset data i acc n =
    acc + (List.range' i n).countP (fun j => !bitAt data j) := by
  induction n generalizing i acc with
  | zero => simp [countUnset]
  | succ n ih =>
    rw [countUnset, ih, List.range'_succ, List.countP_cons]
    cases bitAt data i <;> simp <;> omega

/-- Scans the slice's bitmap only. An omitted bitmap gives the constant-time path. -/
def Checked.nullCount (v : Checked) : Nat :=
  match v.view.column.validity with
  | none => 0
  | some data => countUnset data v.view.window.offset 0 v.view.window.length

theorem Checked.nullCount_eq (v : Checked) :
    v.nullCount = v.decode.countP Cell.isNull := by
  simp only [nullCount, decode, Window.collect, List.countP_map, Function.comp_def,
    Column.row_isNull]
  cases v.view.column.validity <;> simp [Bitmap.valid, countUnset_eq]

theorem Checked.slice_nullCount (v : Checked) (steps : Plan) :
    (v.slice steps).nullCount =
    (steps.logical (v.view.column.logical v.view.window)).countP Cell.isNull := by
  rw [nullCount_eq, slice_correct]

end Arrow

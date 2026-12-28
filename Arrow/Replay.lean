import Arrow.Diff

/-!
# Replaying concrete comparisons in the kernel

Array indexing has a different cost in kernel reduction than in compiled
code. For dense byte columns the proof can traverse a list once. Compiled
slice and audit operations still use the original physical reader.
-/

namespace Arrow.Replay

def ofByte (signed : Bool) (x : UInt8) : Cell :=
  .integer (if signed && decide (128 ≤ x.toNat) then (x.toNat : Int) - 256 else x.toNat)

def read (w : Window) : Column → List Cell
  | .integer none .w8 signed bytes =>
    ((bytes.data.toList.drop w.offset).take w.length).map (ofByte signed)
  | c => w.collect c.row

theorem read_correct (c : Column) (w : Window) (h : c.WellFormed w) :
    read w c = w.collect c.row := by
  cases c with
  | integer valid width signed bytes =>
    cases valid with
    | none =>
      cases width with
      | w8 =>
        have bound : w.stop ≤ bytes.size := by
          simpa [WordWidth.bytes] using (show w.stop * WordWidth.w8.bytes ≤ bytes.size from h.2)
        rw [read, ← w.collect_bytes _ bound]
        simp [Window.collect, List.map_map, Function.comp_def, ofByte, Column.row,
          Bitmap.valid, WordWidth.value, WordWidth.bytes, WordWidth.signBit, loadLE]
      | _ => rfl
    | some => rfl
  | _ => rfl

def cells (cs : Chunked) : List Cell :=
  cs.parts.flatMap fun c => read c.view.window c.view.column

theorem cells_eq (cs : Chunked) : cells cs = cs.decode := by
  unfold cells Chunked.decode
  congr 1
  funext c
  exact read_correct _ _ c.wf

def indices (source : Chunked) (steps : Plan) (candidate : Chunked) : List Nat :=
  let selected := source.slice steps
  (diffRows (cells selected) (cells candidate) (max selected.length candidate.length)).rows

theorem indices_eq (source : Chunked) (steps : Plan) (candidate : Chunked) :
    indices source steps candidate = source.changedRows steps candidate := by
  simp only [indices, cells_eq, Chunked.changedRows, Chunked.diffSlice]

end Arrow.Replay

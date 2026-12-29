import Arrow.Keyed
import Arrow.KernelSort

/-!
# Replaying concrete comparisons in the kernel

Array indexing has a different cost in kernel reduction than in compiled
code. For dense byte columns the proof can traverse a list once. Compiled
slice and audit operations still use the original physical reader.
-/

namespace Arrow.Replay

def ofByte (signed : Bool) (x : UInt8) : Cell :=
  .integer (if signed && decide (128 ≤ x.toNat) then (x.toNat : Int) - 256 else x.toNat)

/-- Keep a cursor at the current validity byte. Repeatedly indexing
    the original array makes kernel reduction quadratic on long bitmaps. -/
private def mask (v : Bitmap) (i : Nat) : Option (List UInt8) :=
  v.map fun b => b.data.toList.drop (i / 8)

private def bit (m : Option (List UInt8)) (i : Nat) : Bool :=
  match m with
  | none => true
  | some bs => (bs.headD 0).toNat.testBit (i % 8)

private def advance (m : Option (List UInt8)) (i : Nat) : Option (List UInt8) :=
  m.map (·.drop ((i + 1) / 8 - i / 8))

private theorem bit_eq (v : Bitmap) (i : Nat) : bit (mask v i) i = v.valid i := by
  cases v with
  | none => rfl
  | some bytes =>
    simp only [mask, Option.map_some, bit, List.headD_eq_head?_getD, List.head?_drop,
      Array.getElem?_toList, Bitmap.valid, bitAt, Window.byte]
    rfl

private theorem advance_eq (v : Bitmap) (i : Nat) : advance (mask v i) i = mask v (i+1) := by
  cases v <;> simp [advance, mask, List.drop_drop,
    show i / 8 + ((i+1) / 8 - i / 8) = (i+1) / 8 by omega]

/-- Traverse fixed-width integer data once, including int64 sample IDs.
    Splitting off each word avoids repeated array indexing during reduction. -/
private def words (valid : Option (List UInt8)) (width : WordWidth) (signed : Bool)
    (i : Nat) (bytes : List UInt8) : Nat → List Cell
  | 0 => []
  | n + 1 =>
    let cell := if bit valid i then
        let x := (bytes.take width.bytes).foldr (fun b m => b.toNat + 256 * m) 0
        let value := if signed && decide (width.signBit ≤ x) then
            (x : Int) - (256 ^ width.bytes : Nat) else (x : Int)
        Cell.integer value
      else Cell.null
    cell :: words (advance valid i) width signed (i+1) (bytes.drop width.bytes) n

private theorem words_eq (valid : Bitmap) (width : WordWidth) (signed : Bool)
    (b : ByteArray) (i n : Nat) (fits : (i+n) * width.bytes ≤ b.size) :
    words (mask valid i) width signed i (b.data.toList.drop (i * width.bytes)) n =
      (Window.mk i n).collect (.integer valid width signed b : Column).row := by
  induction n generalizing i with
  | zero => simp [words, Window.collect]
  | succ n ih =>
    have full : (i+1+n) * width.bytes ≤ b.size := by
      rwa [show i+1+n = i+(n+1) by omega]
    have head : i * width.bytes + width.bytes ≤ b.size := by
      rw [← Nat.succ_mul]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (show i+1 ≤ i+1+n by omega)) full
    rw [words, bit_eq, advance_eq]
    simp only [List.drop_drop, ← Nat.succ_mul, ih _ full, Window.collect, List.range'_succ,
      List.map_cons, Column.row, WordWidth.value, loadLE_digits _ _ _ head]

def read (w : Window) : Column → List Cell
  | .integer none .w8 signed bytes =>
    ((bytes.data.toList.drop w.offset).take w.length).map (ofByte signed)
  | .integer valid width signed data =>
    words (mask valid w.offset) width signed w.offset
      (data.data.toList.drop (w.offset * width.bytes)) w.length
  | c => w.collect c.row

theorem read_correct (c : Column) (w : Window) (h : c.WellFormed w) :
    read w c = w.collect c.row := by
  cases c with
  | integer valid width signed bytes =>
    have hw := words_eq valid width signed bytes w.offset w.length h.2
    cases valid with
    | none =>
      cases width with
      | w8 =>
        have bound : w.stop ≤ bytes.size := by
          simpa [WordWidth.bytes] using (show w.stop * WordWidth.w8.bytes ≤ bytes.size from h.2)
        rw [read, ← w.collect_bytes _ bound]
        simp [Window.collect, List.map_map, Function.comp_def, ofByte, Column.row,
          Bitmap.valid, WordWidth.value, WordWidth.bytes, WordWidth.signBit, loadLE]
      | _ => exact hw
    | some => exact hw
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

/-- Compare key, payload and original position together. -/
def equalLocations : List Keyed.Located → List Keyed.Located → Bool
  | [], [] => true
  | x :: xs, y :: ys =>
    decide (x.1.1 = y.1.1) && x.1.2.equal y.1.2 && decide (x.2 = y.2) && equalLocations xs ys
  | _, _ => false

theorem equalLocations_iff (xs ys : List Keyed.Located) :
    equalLocations xs ys = true ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [equalLocations]
  | cons x xs ih =>
    cases ys with
    | nil => simp [equalLocations]
    | cons y ys =>
      rcases x with ⟨⟨kx, vx⟩, i⟩
      rcases y with ⟨⟨ky, vy⟩, j⟩
      simp [equalLocations, Cell.equal_iff, ih, and_assoc]

def sortKeys (r : Keyed.Rows) :=
  KernelSort.adaptive r.entries.zipIdx (fun a b => decide (Keyed.key a ≤ Keyed.key b))
    (by simp only [decide_eq_true_eq]; exact fun _ _ _ => Int.le_trans)

/-- Keep the actual take indices in the same reduction as the verdict. -/
def assessTake (x y : Keyed.Rows) : Option (Keyed.Verdict × List Nat) :=
  let xs := sortKeys x
  let ys := sortKeys y
  match Keyed.diagnose x y xs ys with
  | some _ => none
  | none =>
    let pairs := KernelSort.adaptive (xs.zip ys) (fun p q => decide (p.1.2 ≤ q.1.2))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans)
    let a := Keyed.Alignment.mk pairs
    some (a.verdict, a.positions)

theorem assessTake_eq (x y : Keyed.Rows) :
    assessTake x y = (Keyed.align x y).toOption.map (fun a => (a.verdict, a.positions)) := by
  simp only [assessTake, sortKeys, KernelSort.adaptive_eq, Keyed.align, Keyed.restore,
    Keyed.Rows.sorted]
  split <;> rename_i h <;> rw [h] <;> rfl

def assess (x y : Keyed.Rows) : Option Keyed.Verdict :=
  (assessTake x y).map Prod.fst

theorem assess_eq (x y : Keyed.Rows) : assess x y = Keyed.assess x y := by
  rw [assess, assessTake_eq, Keyed.assess, Option.map_map]
  rfl

def withTake (x y : Keyed.Table) : Option (Keyed.Verdict × List Nat) :=
  assessTake ⟨cells x.ids, cells x.values⟩ ⟨cells y.ids, cells y.values⟩

/-- A concrete replay checks the verdict and the exact ID recovery equation.
    Agreement on only the movement count or payloads would be insufficient. -/
theorem withTake_iff {x y : Keyed.Table} {v : Keyed.Verdict} {order : List Nat} :
    withTake x y = some (v, order) ↔
      x.check y = some v ∧ Keyed.gather order y.logical.ids = x.logical.ids.map some := by
  simp only [withTake, cells_eq, assessTake_eq]
  change (x.align y).toOption.map (fun a => (a.verdict, a.positions)) = some (v, order) ↔
    (x.align y).toOption.map Keyed.Alignment.verdict = some v ∧ _
  cases h : x.align y with
  | error _ =>
    change none = some (v, order) ↔ none = some v ∧ _
    simp
  | ok a =>
    have sound := Keyed.Table.align_sound h
    have ids : a.positions = order ↔ Keyed.gather order y.logical.ids = x.logical.ids.map some :=
      ⟨fun e => e ▸ sound.gather_ids, fun e => (sound.unique_gather e).symm⟩
    change some (a.verdict, a.positions) = some (v, order) ↔ some a.verdict = some v ∧ _
    simp [ids]

/-- The candidate take used by an external consumer is forced by the verified rows. -/
theorem uniqueTake {x y : Keyed.Table} {v : Keyed.Verdict} {order : List Nat}
    (h : withTake x y = some (v, order)) (other : List Nat) :
    Keyed.gather other y.logical.ids = x.logical.ids.map some ↔ other = order := by
  obtain ⟨checked, ids⟩ := withTake_iff.mp h
  obtain ⟨_, aligned, _⟩ := Keyed.Table.certified checked
  exact ⟨fun ok => (aligned.unique_gather ok).trans (aligned.unique_gather ids).symm,
    fun e => e.symm ▸ ids⟩

def keyed (x y : Keyed.Table) : Option Keyed.Verdict :=
  assess ⟨cells x.ids, cells x.values⟩ ⟨cells y.ids, cells y.values⟩

theorem keyed_eq (x y : Keyed.Table) : keyed x y = x.check y := by
  simp only [keyed, cells_eq, Keyed.Table.check, Keyed.Table.decode, assess_eq]

/-- One independently reduced physical chunk. The equality is checked
    before global alignment, so the join proof never needs to re-decode
    all four byte streams at once. -/
structure Block where
  raw : Checked
  data : List Cell
  exactRead : read raw.view.window raw.view.column = data

def physical (blocks : List Block) : Chunked := ⟨blocks.map Block.raw⟩

def logical (blocks : List Block) : List Cell := blocks.flatMap Block.data

theorem cells_physical (blocks : List Block) :
    cells (physical blocks) = logical blocks := by
  unfold cells physical logical
  rw [List.flatMap_map]
  congr 1
  funext b
  exact b.exactRead

end Arrow.Replay

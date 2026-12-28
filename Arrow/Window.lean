import Std

/-! A slice is metadata in units of slots. Theorems here include empty and
    out-of-range requests. All slice parameters are nonnegative. -/

namespace Arrow

structure Window where
  offset : Nat
  length : Nat
  deriving Repr, DecidableEq

namespace Window

def stop (w : Window) := w.offset + w.length

def Contains (w : Window) (i : Nat) : Prop :=
  w.offset ≤ i ∧ i < w.stop

def Inside (v w : Window) : Prop :=
  w.offset ≤ v.offset ∧ v.stop ≤ w.stop

def slice (w : Window) (start count : Nat) : Window :=
  ⟨w.offset + min start w.length, min count (w.length - start)⟩

theorem slice_inside (w : Window) (start count : Nat) :
    (w.slice start count).Inside w := by
  simp only [Inside, stop, slice]
  omega

theorem slice_exact (w : Window) {start count : Nat} (h : start + count ≤ w.length) :
    w.slice start count = ⟨w.offset + start, count⟩ := by
  simp [slice, Nat.min_eq_left (show start ≤ w.length by omega),
    Nat.min_eq_left (show count ≤ w.length - start by omega)]

theorem slice_twice (w : Window) (a n b m : Nat) :
    (w.slice a n).slice b m = w.slice (a + min n b) (min m (n - b)) := by
  simp only [slice, Window.mk.injEq]
  omega

theorem slice_all (w : Window) : w.slice 0 w.length = w := by
  simp [slice]

variable {α : Type}

/-- Enumerate physical indices only in the requested window. -/
def collect (w : Window) (read : Nat → α) : List α :=
  (List.range' w.offset w.length).map read

@[simp] theorem length_collect (w : Window) (read : Nat → α) :
    (w.collect read).length = w.length := by simp [collect]

theorem getElem_collect (w : Window) (read : Nat → α) (i : Nat)
    (hi : i < (w.collect read).length) :
    (w.collect read)[i] = read (w.offset + i) := by
  simp [collect, List.getElem_range']

theorem collect_congr {w : Window} {f g : Nat → α} (h : ∀ i, w.Contains i → f i = g i) :
    w.collect f = w.collect g := by
  apply List.map_congr_left
  exact fun i hi => h i (List.mem_range'_1.mp hi)

/-- The common slicing law, independent of the physical slot representation. -/
theorem collect_slice (w : Window) (read : Nat → α) (start count : Nat) :
    (w.slice start count).collect read = ((w.collect read).drop start).take count := by
  apply List.ext_getElem
  · simp [slice]
  intro i hi _
  rw [getElem_collect, List.getElem_take, List.getElem_drop, getElem_collect]
  simp only [length_collect, slice] at hi ⊢
  congr 1
  omega

/-- Read bytes by physical address. Validated slots never use the fallback. -/
def byte (a : ByteArray) (i : Nat) : UInt8 :=
  a[i]?.getD 0

theorem byte_in_bounds (a : ByteArray) (i : Nat) (h : i < a.size) : byte a i = a[i] := by
  simp [byte, getElem?_pos a i h]

/-- The physical byte gather equals a logical sublist of the whole data buffer. -/
theorem collect_bytes (w : Window) (a : ByteArray) (h : w.stop ≤ a.size) :
    w.collect (byte a) = (a.data.toList.drop w.offset).take w.length := by
  unfold stop at h
  apply List.ext_getElem
  · simp
    omega
  intro i hi _
  simp only [length_collect] at hi
  rw [getElem_collect, byte_in_bounds a (w.offset + i) (by omega), List.getElem_take,
    List.getElem_drop, Array.getElem_toList]
  rfl

end Window
end Arrow

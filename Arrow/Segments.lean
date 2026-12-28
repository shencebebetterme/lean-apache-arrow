import Arrow.Buffers

/-! The shared layout for Binary, LargeBinary, List and LargeList.
    A capacity is a byte count for Binary or a logical child length for List. -/

namespace Arrow

structure Segments where
  validity : Bitmap
  width : OffsetWidth
  offsets : ByteArray

namespace Segments

def boundary (s : Segments) (i : Nat) :=
  loadLE s.offsets (i * s.width.word.bytes) s.width.word.bytes

def span (s : Segments) (i : Nat) : Window :=
  ⟨s.boundary i, s.boundary (i + 1) - s.boundary i⟩

/-- The sign bit must be clear even if the buffer capacity exceeds the signed limit. -/
def Legal (s : Segments) (cap i : Nat) : Prop :=
  s.boundary i < s.width.word.signBit ∧ s.boundary i ≤ cap

/-- Global, inclusive condition on all pairs of boundaries. Nulls get no exception. -/
def Ordered (s : Segments) (cap first last : Nat) : Prop :=
  (∀ i, first ≤ i → i ≤ last → s.Legal cap i) ∧
  ∀ i j, first ≤ i → i ≤ j → j ≤ last → s.boundary i ≤ s.boundary j

def WellFormed (s : Segments) (cap : Nat) (w : Window) : Prop :=
  s.validity.Covers w ∧
  (w.stop + 1) * s.width.word.bytes ≤ s.offsets.size ∧
  s.Ordered cap w.offset w.stop

private def checkOffset (s : Segments) (cap i : Nat) : Option Fault :=
  let x := s.boundary i
  if s.width.word.signBit ≤ x then some (.negativeOffset i)
  else if cap < x then some (.outOfBounds i x cap)
  else none

/-- A linear scan of adjacent boundaries. The zero-length case checks the sentinel. -/
private def scan (s : Segments) (cap i : Nat) : Nat → Option Fault
  | 0 => s.checkOffset cap i
  | n + 1 =>
    match s.checkOffset cap i with
    | some f => some f
    | none =>
      if s.boundary i ≤ s.boundary (i + 1) then s.scan cap (i + 1) n
      else some (.descending i (s.boundary i) (s.boundary (i + 1)))

/-- Check extents first, so missing bytes cannot be silently interpreted as zero. -/
def validate (s : Segments) (cap : Nat) (w : Window) : Option Fault :=
  let needed := (w.stop + 1) * s.width.word.bytes
  if !s.validity.check w then some (.shortValidity w.stop)
  else if s.offsets.size < needed then some (.shortOffsets needed s.offsets.size)
  else s.scan cap w.offset w.length

private theorem checkOffset_iff (s : Segments) (cap i : Nat) :
    s.checkOffset cap i = none ↔ s.Legal cap i := by
  simp only [checkOffset, Legal]
  split
  · simp; omega
  · split <;> simp <;> omega

private theorem ordered_start (s : Segments) (cap i : Nat) :
    s.Ordered cap i i ↔ s.Legal cap i := by
  constructor
  · exact fun h => h.1 i (by omega) (by omega)
  intro h
  constructor
  · intro j lo hi
    rwa [show j = i by omega]
  · intro j k lo hjk hi
    simp [show k = j by omega]

private theorem ordered_step (s : Segments) (cap i n : Nat) :
    s.Ordered cap i (i + (n + 1)) ↔
    s.Legal cap i ∧ s.boundary i ≤ s.boundary (i + 1) ∧ s.Ordered cap (i + 1) (i + 1 + n) := by
  constructor
  · intro h
    refine ⟨h.1 i (by omega) (by omega), h.2 i (i + 1) (by omega) (by omega) (by omega), ?_, ?_⟩
    · exact fun j lo hi => h.1 j (by omega) (by omega)
    · exact fun j k lo hjk hi => h.2 j k (by omega) hjk (by omega)
  · rintro ⟨h, step, tail⟩
    constructor
    · intro j lo hi
      by_cases he : j = i
      · exact he.symm ▸ h
      exact tail.1 j (by omega) (by omega)
    · intro j k lo hjk hi
      by_cases he : j = i
      · subst j
        by_cases hk : k = i
        · exact hk ▸ Nat.le_refl _
        exact Nat.le_trans step (tail.2 (i + 1) k (by omega) (by omega) (by omega))
      exact tail.2 j k (by omega) hjk (by omega)

private theorem scan_iff (s : Segments) (cap i n : Nat) :
    s.scan cap i n = none ↔ s.Ordered cap i (i + n) := by
  induction n generalizing i with
  | zero => simp [scan, ordered_start, checkOffset_iff]
  | succ n ih =>
    rw [scan, ordered_step, ← checkOffset_iff]
    cases s.checkOffset cap i with
    | some f => simp
    | none => by_cases h : s.boundary i ≤ s.boundary (i + 1) <;> simp [h, ih]

theorem validate_iff (s : Segments) (cap : Nat) (w : Window) :
    s.validate cap w = none ↔ s.WellFormed cap w := by
  simp only [validate, WellFormed, ← Bitmap.check_iff, Window.stop]
  cases s.validity.check w <;> simp
  by_cases h : s.offsets.size < (w.offset + w.length + 1) * s.width.word.bytes
  · simp [h, Nat.not_le_of_lt h]
  · simp [h, Nat.le_of_not_gt h, scan_iff]

namespace WellFormed

variable {s : Segments} {cap : Nat} {v w : Window}

/-- The subview can reuse the original offsets verbatim, including a nonzero first offset. -/
theorem inside (h : s.WellFormed cap w) (sub : v.Inside w) : s.WellFormed cap v := by
  rcases sub with ⟨lo, hi⟩
  refine ⟨h.1.inside ⟨lo, hi⟩, ?_, ?_, ?_⟩
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hi)) h.2.1
  · exact fun i a b => h.2.2.1 i (by omega) (by omega)
  · exact fun i j a ij b => h.2.2.2 i j (by omega) ij (by omega)

/-- Every byte of every required offset, including the terminal offset, lies in the buffer. -/
theorem offset_address (h : s.WellFormed cap w) {i k : Nat} (hi : i ≤ w.stop)
    (hk : k < s.width.word.bytes) : i * s.width.word.bytes + k < s.offsets.size := by
  have hs := Nat.mul_le_mul_right s.width.word.bytes (Nat.succ_le_succ hi)
  rw [Nat.succ_mul] at hs
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (Nat.le_trans hs h.2.1)

theorem span_stop (h : s.WellFormed cap w) {i : Nat} (hi : w.Contains i) :
    (s.span i).stop = s.boundary (i + 1) := by
  exact Nat.add_sub_of_le (h.2.2.2 i (i + 1) hi.1 (Nat.le_succ i) hi.2)

theorem span_bound (h : s.WellFormed cap w) {i : Nat} (hi : w.Contains i) :
    (s.span i).stop ≤ cap := by
  rw [h.span_stop hi]
  exact (h.2.2.1 (i + 1) (Nat.le_trans hi.1 (Nat.le_succ i)) hi.2).2

theorem data_address (h : s.WellFormed cap w) {i k : Nat} (hi : w.Contains i)
    (hk : k < (s.span i).length) : (s.span i).offset + k < cap :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) (h.span_bound hi)

/-- Distinct slots never overlap, including when null slots hide nonempty spans. -/
theorem disjoint (h : s.WellFormed cap w) {i j : Nat}
    (hi : w.Contains i) (hj : w.Contains j) (ij : i < j) :
    (s.span i).stop ≤ (s.span j).offset := by
  rw [h.span_stop hi]
  exact h.2.2.2 (i + 1) j (Nat.le_trans hi.1 (Nat.le_succ i)) ij (Nat.le_of_lt hj.2)

end WellFormed
end Segments
end Arrow

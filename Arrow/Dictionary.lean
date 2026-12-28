import Arrow.Buffers

/-! Signed dictionary indices are little-endian words with a separate validity
    bitmap. Only valid indices must lie in the dictionary's logical window. -/

namespace Arrow

structure DictionaryIndices where
  validity : Bitmap
  width : WordWidth
  data : ByteArray

namespace DictionaryIndices

def value (keys : DictionaryIndices) (i : Nat) : Int :=
  keys.width.value true keys.data i

/-- The slot relative to the start of the dictionary. A negative word is
    rejected before converting it to a natural number on a valid row. -/
def slot (keys : DictionaryIndices) (i : Nat) : Nat :=
  (keys.value i).toNat

def Legal (keys : DictionaryIndices) (capacity i : Nat) : Prop :=
  keys.validity.valid i = true → 0 ≤ keys.value i ∧ keys.slot i < capacity

def WellFormed (keys : DictionaryIndices) (capacity : Nat) (w : Window) : Prop :=
  keys.validity.Covers w ∧ w.stop * keys.width.bytes ≤ keys.data.size ∧
  ∀ i, w.Contains i → keys.Legal capacity i

private def checkKey (keys : DictionaryIndices) (capacity i : Nat) : Option Fault :=
  if keys.validity.valid i then
    let key := keys.value i
    if key < 0 then some (.negativeIndex i)
    else if key.toNat < capacity then none
    else some (.indexOutOfBounds i key.toNat capacity)
  else none

private def scan (keys : DictionaryIndices) (capacity i : Nat) : Nat → Option Fault
  | 0 => none
  | n+1 =>
    match keys.checkKey capacity i with
    | some fault => some fault
    | none => keys.scan capacity (i+1) n

def validate (keys : DictionaryIndices) (capacity : Nat) (w : Window) : Option Fault :=
  let needed := w.stop * keys.width.bytes
  if !keys.validity.check w then some (.shortValidity w.stop)
  else if keys.data.size < needed then some (.shortValues needed keys.data.size)
  else keys.scan capacity w.offset w.length

private theorem checkKey_iff (keys : DictionaryIndices) (capacity i : Nat) :
    keys.checkKey capacity i = none ↔ keys.Legal capacity i := by
  cases h : keys.validity.valid i <;> simp [checkKey, Legal, slot, h]
  split
  · simp; omega
  · split <;> simp <;> omega

private theorem scan_iff (keys : DictionaryIndices) (capacity i n : Nat) :
    keys.scan capacity i n = none ↔
    ∀ j, i ≤ j → j < i + n → keys.Legal capacity j := by
  induction n generalizing i with
  | zero => exact ⟨fun _ j lo hi => False.elim (by omega), fun _ => rfl⟩
  | succ n ih =>
    have step : (∀ j, i ≤ j → j < i + (n+1) → keys.Legal capacity j) ↔
        keys.Legal capacity i ∧ (∀ j, i+1 ≤ j → j < i+1+n → keys.Legal capacity j) := by
      constructor
      · intro h
        exact ⟨h i (by omega) (by omega), fun j lo hi => h j (by omega) (by omega)⟩
      · rintro ⟨head, tail⟩ j lo hi
        by_cases same : i = j
        · exact same ▸ head
        exact tail j (by omega) (by omega)
    rw [scan, step, ← checkKey_iff, ← ih]
    cases keys.checkKey capacity i <;> simp

theorem validate_iff (keys : DictionaryIndices) (capacity : Nat) (w : Window) :
    keys.validate capacity w = none ↔ keys.WellFormed capacity w := by
  simp only [validate, WellFormed, ← Bitmap.check_iff, Window.Contains, Window.stop]
  cases keys.validity.check w <;> simp
  by_cases h : keys.data.size < (w.offset + w.length) * keys.width.bytes
  · simp [h, Nat.not_le_of_lt h]
  · simp [h, Nat.le_of_not_gt h, scan_iff]

namespace WellFormed

variable {keys : DictionaryIndices} {capacity : Nat} {v w : Window}

theorem inside (h : keys.WellFormed capacity w) (sub : v.Inside w) :
    keys.WellFormed capacity v := by
  refine ⟨h.1.inside sub, Nat.le_trans (Nat.mul_le_mul_right _ sub.2) h.2.1, ?_⟩
  exact fun i hi => h.2.2 i ⟨Nat.le_trans sub.1 hi.1, Nat.lt_of_lt_of_le hi.2 sub.2⟩

theorem target {dw : Window} (h : keys.WellFormed dw.length w) {i : Nat}
    (hi : w.Contains i) (valid : keys.validity.valid i = true) :
    0 ≤ keys.value i ∧ dw.Contains (dw.offset + keys.slot i) := by
  obtain ⟨sign, bound⟩ := h.2.2 i hi valid
  exact ⟨sign, Nat.le_add_right _ _, Nat.add_lt_add_left bound dw.offset⟩

end WellFormed
end DictionaryIndices

end Arrow

import Arrow.Window

/-! Little-endian buffer primitives and the checks required before using them.
    Sizes and addresses are mathematical naturals. -/

namespace Arrow

/-- Absence represents all valid. A present bitmap is indexed least significant bit first. -/
abbrev Bitmap := Option ByteArray

def bitAt (data : ByteArray) (i : Nat) : Bool :=
  (Window.byte data (i / 8)).toNat.testBit (i % 8)

theorem bitAt_eq (data : ByteArray) (i : Nat) (h : i < data.size * 8) :
    bitAt data i = decide ((data[i / 8]'(by omega)).toNat / 2 ^ (i % 8) % 2 = 1) := by
  rw [bitAt, Window.byte_in_bounds data (i / 8) (by omega), Nat.testBit_eq_decide_div_mod_eq]

namespace Bitmap

def valid (bitmap : Bitmap) (i : Nat) : Bool :=
  match bitmap with
  | none => true
  | some bytes => bitAt bytes i

def Covers (bitmap : Bitmap) (w : Window) : Prop :=
  ∀ data, bitmap = some data → w.stop ≤ data.size * 8

def check (bitmap : Bitmap) (w : Window) : Bool :=
  match bitmap with
  | none => true
  | some bytes => decide (w.stop ≤ bytes.size * 8)

theorem check_iff (b : Bitmap) (w : Window) : b.check w = true ↔ b.Covers w := by
  cases b <;> simp [check, Covers]

theorem Covers.inside {b : Bitmap} {v w : Window} (h : b.Covers w) (sub : v.Inside w) :
    b.Covers v :=
  fun d hd => Nat.le_trans sub.2 (h d hd)

/-- In particular, no bit of an out-of-bounds byte can affect a validated slot. -/
theorem Covers.address {b : Bitmap} {data : ByteArray} {w : Window} (h : b.Covers w)
    (hb : b = some data) {i : Nat} (hi : w.Contains i) : i / 8 < data.size := by
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).mpr (Nat.lt_of_lt_of_le hi.2 (h data hb))

theorem Covers.read {b : Bitmap} {data : ByteArray} {w : Window} (h : b.Covers w)
    (hb : b = some data) {i : Nat} (hi : w.Contains i) :
    b.valid i = decide ((data[i / 8]'(h.address hb hi)).toNat / 2 ^ (i % 8) % 2 = 1) := by
  have bound := Nat.lt_of_lt_of_le hi.2 (h data hb)
  subst b
  exact bitAt_eq data i bound

end Bitmap

/-- Load exactly `n` bytes at `start`, with byte 0 the least significant digit. -/
def loadLE (data : ByteArray) (start : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (Window.byte data start).toNat + 256 * loadLE data (start + 1) n

theorem loadLE_lt (data : ByteArray) (start n : Nat) : loadLE data start n < 256 ^ n := by
  induction n generalizing start with
  | zero => simp [loadLE]
  | succ n ih =>
    rw [loadLE, Nat.pow_succ]
    have hb := UInt8.toNat_lt (Window.byte data start)
    have h := ih (start + 1)
    omega

/-- Under the size check, every byte used is exactly the byte at the specified address. -/
theorem loadLE_digits (data : ByteArray) (start n : Nat) (h : start + n ≤ data.size) :
    loadLE data start n =
      ((data.data.toList.drop start).take n).foldr (fun b m => b.toNat + 256 * m) 0 := by
  induction n generalizing start with
  | zero => simp [loadLE]
  | succ n ih =>
    have hl : start < data.data.toList.length := by simp; omega
    rw [loadLE, ih (start + 1) (by omega), List.drop_eq_getElem_cons hl,
      List.take_succ_cons, List.foldr_cons, Window.byte_in_bounds _ _ (by omega),
      Array.getElem_toList]
    rfl

inductive WordWidth where
  | w8 | w16 | w32 | w64
  deriving Repr, DecidableEq

namespace WordWidth

def bytes : WordWidth → Nat
  | .w8 => 1
  | .w16 => 2
  | .w32 => 4
  | .w64 => 8

def signBit (w : WordWidth) := 2 ^ (8 * w.bytes - 1)

theorem double_signBit (w : WordWidth) : 256 ^ w.bytes = 2 * w.signBit := by
  cases w <;> decide

def value (w : WordWidth) (signed : Bool) (data : ByteArray) (i : Nat) : Int :=
  let n := loadLE data (i * w.bytes) w.bytes
  if signed && decide (w.signBit ≤ n) then (n : Int) - (256 ^ w.bytes : Nat) else (n : Int)

theorem signed_range (w : WordWidth) (data : ByteArray) (i : Nat) :
    -(w.signBit : Int) ≤ w.value true data i ∧ w.value true data i < w.signBit := by
  have h := loadLE_lt data (i * w.bytes) w.bytes
  simp only [value, Bool.true_and, decide_eq_true_eq, double_signBit] at *
  split <;> omega

theorem unsigned_range (w : WordWidth) (data : ByteArray) (i : Nat) :
    0 ≤ w.value false data i ∧ w.value false data i < (256 ^ w.bytes : Nat) := by
  have h := loadLE_lt data (i * w.bytes) w.bytes
  simp only [value, Bool.false_and, Bool.false_eq_true, ite_false]
  omega

theorem address (w : WordWidth) {i bytes : Nat} {v : Window}
    (h : v.stop * w.bytes ≤ bytes) (hi : v.Contains i) {k : Nat} (hk : k < w.bytes) :
    i * w.bytes + k < bytes := by
  have hs := Nat.mul_le_mul_right w.bytes (Nat.succ_le_of_lt hi.2)
  rw [Nat.succ_mul] at hs
  omega

end WordWidth

inductive OffsetWidth where
  | i32 | i64
  deriving Repr, DecidableEq

def OffsetWidth.word : OffsetWidth → WordWidth
  | .i32 => .w32
  | .i64 => .w64

/-- Validation diagnostics include physical indices so producers can locate bad metadata.
    The bytes hidden by nulls are never part of an error message. -/
inductive Fault where
  | shortValidity (slots : Nat)
  | shortBits (slots bytes : Nat)
  | shortValues (needed actual : Nat)
  | shortOffsets (needed actual : Nat)
  | negativeOffset (index : Nat)
  | outOfBounds (index offset capacity : Nat)
  | descending (index left right : Nat)
  | negativeIndex (index : Nat)
  | indexOutOfBounds (index key capacity : Nat)
  | dictionary (reason : Fault)
  | child (reason : Fault)
  deriving Repr, DecidableEq

end Arrow

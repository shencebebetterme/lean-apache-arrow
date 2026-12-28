import Arrow.DeliveryOrder
import Arrow.KernelSort

/-! Two ARC questions with identical model choices and opposite outcomes.

    Allen Institute for AI, ARC, Clark et al. (2018), CC BY-SA 4.0.
    https://huggingface.co/datasets/allenai/ai2_arc/tree/210d026faf9955653af8916fad021475a3f00453
    The two rows of derived data below use zero-based answer indices.
    https://creativecommons.org/licenses/by-sa/4.0/
    Qwen2.5, Qwen3 and Helium, recode → raw. See docs/arc.md for the
    source records and replay instructions. The worker orders are chosen
    here to exercise independent slicing of the two prediction tables. -/

namespace ArcAgreement

open Arrow Arrow.Keyed Arrow.Panel

/-- IDs 232 (Challenge row 232) and 1836 (Easy row 664), uint16 LE.
    Both views skip a hidden slot. The validity bitmap exposes bits 1 and 2. -/
def ids : Checked :=
  ⟨⟨.integer (some ⟨#[6]⟩) .w16 false ⟨#[0,0, 232,0, 44,7]⟩, ⟨1, 2⟩⟩,
   (Column.validate_iff _ _).mp (by rfl)⟩

def answers (a b : UInt8) : Checked :=
  ⟨⟨.integer (some ⟨#[6]⟩) .w8 false ⟨#[255, a, b]⟩, ⟨1, 2⟩⟩,
   (Column.validate_iff _ _).mp (by rfl)⟩

def table (a b : UInt8) : Table := ⟨⟨[ids]⟩, ⟨[answers a b]⟩⟩

def reverse (x : Table) : Table :=
  Delivery.stack [Delivery.view x 1 1, Delivery.view x 0 1]

def gold := table 0 1
def before := table 0 0
def after := table 1 1

def workers : List Track :=
  [⟨before, reverse after⟩, ⟨reverse before, after⟩, ⟨reverse before, reverse after⟩]

def vote (id label : Nat) (a b : Nat) : Vote :=
  ⟨id, .integer label, .integer 0, .integer 1, a, b⟩

def expected : Matrix :=
  [[vote 232 0 0 1, vote 232 0 1 0, vote 232 0 1 1],
   [vote 1836 1 1 0, vote 1836 1 0 1, vote 1836 1 0 0]]

/-- From physical buffers to exact question identities and both worker positions. -/
theorem physical : Panel.join gold workers = some expected := by
  simp only [workers, Panel.join, Table.align, Keyed.align, Rows.sorted, restore,
    ← KernelSort.sort_eq]
  rfl

theorem assignment : Exact gold workers expected := exact_join physical

theorem transitions :
    (Panel.join gold workers).map (List.map (List.map Vote.event)) =
      some [[.loss, .loss, .loss], [.gain, .gain, .gain]] := by
  rw [physical]
  rfl

def accuracy (m : Matrix) (read : Vote → Cell) : List Nat :=
  [0, 1, 2].map fun j => m.countP fun row =>
    match row[j]? with
    | none => false
    | some v => (read v).equal v.gold

/-- The aggregate score of every model and the unanimity on every
    question stay fixed, while all six individual choices change. -/
theorem unchanged_scores :
    (Panel.join gold workers).map (fun m =>
      (accuracy m Vote.baseline, accuracy m Vote.candidate, m.map outcome)) =
    some ([1, 1, 1], [1, 1, 1], List.replicate 2 ⟨3, false, false, true, true, .newChoice⟩) := by
  rw [physical]
  decide +kernel

#print axioms physical
#print axioms assignment
#print axioms transitions
#print axioms unchanged_scores

end ArcAgreement

import Arrow.Column

/-! An end-to-end contract for checking a column, slicing it without rebuilding
    buffers, then materializing only the requested slots. -/

namespace Arrow

structure Request where
  start : Nat
  count : Nat
  deriving Repr, DecidableEq

abbrev Plan := List Request

/-- Fuse a chain of relative slices, without reading a single byte. -/
def Plan.window (steps : Plan) (w : Window) : Window :=
  steps.foldl (fun v r => v.slice r.start r.count) w

def Plan.logical {α : Type} (steps : Plan) (xs : List α) : List α :=
  steps.foldl (fun ys r => (ys.drop r.start).take r.count) xs

theorem Plan.inside (steps : Plan) (w : Window) : (steps.window w).Inside w := by
  induction steps generalizing w with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons r steps ih =>
    have h := ih (w.slice r.start r.count)
    have g := w.slice_inside r.start r.count
    exact ⟨Nat.le_trans g.1 h.1, Nat.le_trans h.2 g.2⟩

theorem Plan.collect {α : Type} (steps : Plan) (w : Window) (read : Nat → α) :
    (steps.window w).collect read = steps.logical (w.collect read) := by
  induction steps generalizing w with
  | nil => rfl
  | cons r steps ih =>
    change (Plan.window steps (w.slice r.start r.count)).collect read =
      Plan.logical steps (((w.collect read).drop r.start).take r.count)
    rw [ih, Window.collect_slice]

structure View where
  column : Column
  window : Window

/-- Validation pays for the whole declared layout once. A slice reuses its proof. -/
structure Checked where
  view : View
  wf : view.column.WellFormed view.window

def View.check (v : View) : Except Fault Checked :=
  match h : v.column.validate v.window with
  | some f => .error f
  | none => .ok ⟨v, (Column.validate_iff _ _).mp h⟩

theorem View.check_ok {v : View} {c : Checked} (h : v.check = .ok c) : c.view = v := by
  unfold check at h
  split at h <;> cases h
  rfl

theorem View.accepted_iff (v : View) :
    (∃ c, v.check = .ok c) ↔ v.column.WellFormed v.window := by
  constructor
  · rintro ⟨c, ok⟩
    rw [← View.check_ok ok]
    exact c.wf
  intro wf
  unfold check
  split
  · rename_i bad
    rw [(Column.validate_iff _ _).mpr wf] at bad
    contradiction
  exact ⟨_, rfl⟩

namespace Checked

def slice (c : Checked) (steps : Plan) : Checked :=
  ⟨⟨c.view.column, steps.window c.view.window⟩, c.wf.inside (steps.inside _)⟩

/-- Explicit materialization step, separate from the metadata-only slice. -/
def decode (c : Checked) : List Cell :=
  c.view.window.collect c.view.column.row

@[simp] theorem length_decode (c : Checked) : c.decode.length = c.view.window.length :=
  Window.length_collect _ _

theorem same_storage (c : Checked) (steps : Plan) :
    (c.slice steps).view.column = c.view.column := rfl

theorem slice_correct (c : Checked) (steps : Plan) :
    (c.slice steps).decode = steps.logical (c.view.column.logical c.view.window) := by
  change (steps.window c.view.window).collect c.view.column.row = _
  rw [Plan.collect, Column.collect_eq_logical c.wf]

end Checked

/-- The checked API used by the CLI. A successful validation suffices for all
    slice plans, all address bounds at every nesting level, and value equality. -/
theorem View.check_slice_decode {v : View} {c : Checked} (ok : v.check = .ok c)
    (steps : Plan) :
    (c.slice steps).view.column = v.column ∧
    (∀ i, (c.slice steps).view.window.Contains i → v.column.Addressable i) ∧
    (c.slice steps).decode = steps.logical (v.column.logical v.window) := by
  rw [← View.check_ok ok]
  exact ⟨c.same_storage steps, fun _ hi => (c.slice steps).wf.addressable hi,
    c.slice_correct steps⟩

/-- Altering only the bytes hidden by one null slot cannot change any row,
    including its visible neighbors, or any subsequent slice of the column. -/
theorem null_bytes_unobservable (s : Segments) (a b : ByteArray) (w : Window)
    (h : s.WellFormed a.size w) (i : Nat) (hi : w.Contains i)
    (masked : s.validity.valid i = false)
    (agree : ∀ k, k < a.size → ¬ (s.span i).Contains k → Window.byte a k = Window.byte b k)
    (steps : Plan) :
    (steps.window w).collect (Column.binary s a).row =
    (steps.window w).collect (Column.binary s b).row := by
  rw [Plan.collect, Plan.collect]
  apply congrArg (Plan.logical steps)
  apply Window.collect_congr
  intro j hj
  by_cases eq : i = j
  · subst j
    exact Column.hidden_payload s a b i masked
  have same : (s.span j).collect (Window.byte a) = (s.span j).collect (Window.byte b) := by
    apply Window.collect_congr
    intro k hk
    apply agree k (Nat.lt_of_lt_of_le hk.2 (h.span_bound hj))
    intro bad
    by_cases lt : i < j
    · have disj := h.disjoint hi hj lt
      exact Nat.not_le_of_lt bad.2 (Nat.le_trans disj hk.1)
    · have disj := h.disjoint hj hi (by omega)
      exact Nat.not_le_of_lt hk.2 (Nat.le_trans disj bad.1)
  simp only [Column.row, same]

end Arrow

import Arrow

open Arrow

-- Index 7 is valid, index 8 is null, index 9 is valid but empty.
private def s : Segments :=
  ⟨some ⟨#[128, 2]⟩, .i32, ⟨#[
    0,0,0,0, 0,0,0,0, 0,0,0,0, 0,0,0,0, 0,0,0,0,
    0,0,0,0, 0,0,0,0, 0,0,0,0, 1,0,0,0, 3,0,0,0, 3,0,0,0]⟩⟩

example : s.validate 3 ⟨7, 3⟩ = none := by decide
example : s.validate 2 ⟨7, 3⟩ = some (.outOfBounds 9 3 2) := by decide
example : (s.span 8).length = 2 ∧ (s.span 9).length = 0 := by decide
example : s.validity.valid 7 = true ∧ s.validity.valid 8 = false ∧
    s.validity.valid 9 = true := by decide
example : (Window.mk 7 3).slice 8 2 = ⟨10, 0⟩ := by decide
example : WordWidth.w16.value true ⟨#[254, 255]⟩ 0 = -2 := by decide

-- A null does not exempt its boundaries from the monotonicity requirement.
private def descending : Segments := ⟨some ⟨#[0]⟩, .i32, ⟨#[1,0,0,0, 0,0,0,0]⟩⟩
example : descending.validate 1 ⟨0, 1⟩ = some (.descending 0 1 0) := by decide

-- A nonzero child offset is independent of the parent window's offset.
private def nested : Column :=
  .list ⟨none, .i32, ⟨#[1,0,0,0, 3,0,0,0]⟩⟩ ⟨7, 3⟩ (.binary s ⟨#[65, 99, 99]⟩)

example : nested.validate ⟨0, 1⟩ = none := by decide
example : nested.row 0 = .list [.null, .binary []] := by rfl

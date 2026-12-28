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

-- The candidate has the right length but replaces the null with valid empty bytes.
private def expected : Checked :=
  ⟨⟨.binary s ⟨#[65, 99, 99]⟩, ⟨7, 3⟩⟩, (Column.validate_iff _ _).mp (by decide)⟩

private def candidate : Checked :=
  ⟨⟨.binary ⟨none, .i32, ⟨#[0,0,0,0, 1,0,0,0, 1,0,0,0, 1,0,0,0]⟩⟩ ⟨#[65]⟩, ⟨0, 3⟩⟩,
   (Column.validate_iff _ _).mp (by decide)⟩

example : (Chunked.mk [expected]).compareSlice [] ⟨[candidate]⟩ =
    some ⟨1, some .null, some (.binary [])⟩ := by rfl

-- The same data split into two descriptors passes value comparison.
example : (Chunked.mk [expected]).compareSlice []
    ⟨[expected.slice [⟨0, 1⟩], expected.slice [⟨1, 2⟩]]⟩ = none := by rfl

-- The scan distinguishes a valid empty binary value from null. Two missing
-- rows at the end still count, including when the absent value was null.
private def xs : List Cell := [.null, .binary [], .integer 5, .list [], .null]
private def ys : List Cell := [.null, .null, .integer 5]

example : diffRows xs ys 2 = ⟨5, 3, 3, [1, 3], some ⟨1, some (.binary []), some .null⟩⟩ := by rfl
example : (diffRows ys xs 10).rows = [1, 3, 4] := by rfl
example : (diffRows [] [.null] 0).first = some ⟨0, none, some .null⟩ := by rfl
example : (diffRows [] [] 42).mismatchCount = 0 := by rfl

-- Changing chunk boundaries leaves the full diff unchanged.
example : (Chunked.mk [expected]).diffSlice []
    ⟨[expected.slice [⟨0, 1⟩], expected.slice [⟨1, 2⟩]]⟩ 10 = ⟨3, 3, 0, [], none⟩ := by rfl
example : (Chunked.mk [expected]).diffSlice [] ⟨[candidate]⟩ 0 =
    ⟨3, 3, 1, [], some ⟨1, some .null, some (.binary [])⟩⟩ := by rfl

-- Only valid keys may index the dictionary. The masked key 0xff would be -1.
private def keys : DictionaryIndices := ⟨some ⟨#[13]⟩, .w8, ⟨#[0, 255, 1, 2]⟩⟩
private def dict : Column := .dictionary keys ⟨7, 3⟩ (.binary s ⟨#[65, 99, 99]⟩)
private def encoded : Checked :=
  ⟨⟨dict, ⟨0, 4⟩⟩, (Column.validate_iff _ _).mp (by decide)⟩

example : keys.validate 3 ⟨0, 4⟩ = none := by decide
example : keys.validate 2 ⟨0, 4⟩ = some (.indexOutOfBounds 3 2 2) := by decide
example : ({keys with validity := none}).validate 3 ⟨0, 4⟩ = some (.negativeIndex 1) := by decide
example : encoded.encodedNullCount = 1 ∧ encoded.nullCount = 2 := by decide
example : (encoded.slice [⟨1, 3⟩]).decode = [.null, .null, .binary []] := by rfl
example : (Chunked.mk [encoded]).compareSlice [⟨2, 2⟩]
    ⟨[expected.slice [⟨1, 2⟩]]⟩ = none := by rfl

-- A writeback may keep the label sequence exactly while reassigning IDs.
private def sourceRows : Keyed.Rows :=
  ⟨[.integer 1003, .integer 1001, .integer 1002, .integer 1004],
   [.integer 0, .integer 1, .null, .integer 1]⟩
private def reorderedRows : Keyed.Rows :=
  ⟨[.integer 1002, .integer 1004, .integer 1001, .integer 1003],
   [.null, .integer 1, .integer 1, .integer 0]⟩

example : Keyed.assess sourceRows reorderedRows = some ⟨4, []⟩ := by
  rw [← Replay.assess_eq]; decide +kernel
example : Keyed.assess sourceRows { reorderedRows with values := sourceRows.values } =
    some ⟨4, [0, 1, 2]⟩ := by
  rw [← Replay.assess_eq]; decide +kernel
example : Keyed.assess sourceRows { reorderedRows with ids := [.integer 1, .integer 1,
    .integer 2, .integer 3] } = none := by
  rw [← Replay.assess_eq]; decide +kernel

-- The longer output can already diverge before the shorter output ends.
example : Tokens.common [10, 11, 12, 13, 14, 15, 99] [10, 11, 12, 13, 14, 16, 15, 99] = 5 := by decide
example : Tokens.valid (.list [.integer 0, .integer 2147483647]) := by decide
example : Tokens.valid (.list [.integer 0, .null]) = false := by decide
example : Tokens.valid .null = false ∧ Tokens.valid (.list []) := by decide

-- The first ID loses its suffix. The second gains a real zero token.
private def requestRows : Keyed.Rows :=
  ⟨[.integer 42, .integer (-7)], [Tokens.encode [10, 99], Tokens.encode []]⟩
private def workerRows : Keyed.Rows :=
  ⟨[.integer (-7), .integer 42], [Tokens.encode [0], Tokens.encode [10]]⟩
example : Tokens.assess requestRows workerRows = some
    (⟨2, [0, 1]⟩, ⟨2, 2, [⟨0, 1, 42, 1, 2, 1, some 99, none⟩,
                         ⟨1, 0, -7, 0, 0, 1, none, some 0⟩]⟩) := by
  rw [← Tokens.replayRows_eq]; decide +kernel

-- IDs move and the group labels change. Only group membership matters.
private def execution : Keyed.Rows :=
  ⟨[.integer 101, .integer 102, .integer 103, .integer 104],
   [.integer 0, .integer 0, .integer 1, .integer 1]⟩
private def renamed : Keyed.Rows :=
  ⟨[.integer 103, .integer 102, .integer 101, .integer 104],
   [.integer 11, .integer 10, .integer 10, .integer 11]⟩
example : Batches.assess execution renamed = some [] := by
  rw [← Batches.replayRows_eq]; decide +kernel
example : Batches.assess execution {renamed with values :=
    [.integer 10, .integer 10, .integer 11, .integer 11]} =
    some [⟨0, 2, 101, 0, 11, 2, 2, some 102, some 104⟩,
          ⟨1, 1, 102, 0, 10, 2, 2, some 101, some 103⟩,
          ⟨2, 0, 103, 1, 10, 2, 2, some 104, some 102⟩,
          ⟨3, 3, 104, 1, 11, 2, 2, some 103, some 101⟩] := by
  rw [← Batches.replayRows_eq]; decide +kernel

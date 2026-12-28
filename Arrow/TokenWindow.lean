import Arrow.Replay

/-! Replaying an Arrow List without restarting the child scan for each
request. Nonzero parent offsets and a sliced child are independent. -/

namespace Arrow.Tokens

/-- List or LargeList with a signed int32 child. The ordinary layout
    check additionally requires the offset widths to agree across sides. -/
def profile (stream : Chunked) : Bool :=
  stream.parts.all fun c =>
    match c.view.column with
    | .list _ _ (.integer _ .w32 true _) => true
    | _ => false

private def consume (s : Segments) (i : Nat) (rest : List Cell) : Nat → List Cell
  | 0 => []
  | n + 1 =>
    let size := (s.span i).length
    let row := if s.validity.valid i then Cell.list (rest.take size) else Cell.null
    row :: consume s (i+1) (rest.drop size) n

/-- A masked list can hide a nonempty span. Both valid and masked
    requests advance to the next physical offset. -/
private theorem consume_eq (s : Segments) (i n cap : Nat) (xs : List Cell)
    (valid : s.WellFormed cap ⟨i, n⟩) :
    consume s i (xs.drop (s.boundary i)) n = (Window.mk i n).collect (fun j =>
      if s.validity.valid j then
        Cell.list ((xs.drop (s.span j).offset).take (s.span j).length)
      else Cell.null) := by
  induction n generalizing i with
  | zero => simp [consume, Window.collect]
  | succ n ih =>
    have sub : (Window.mk (i+1) n).Inside ⟨i, n+1⟩ := by
      simp only [Window.Inside, Window.stop]; omega
    have step : s.boundary i + (s.span i).length = s.boundary (i+1) :=
      valid.span_stop (i := i) (by simp [Window.Contains, Window.stop])
    rw [consume]
    simp only [List.drop_drop, step, ih _ (valid.inside sub),
      Window.collect, List.range'_succ, List.map_cons]
    rfl

/-- Read the child once, skip unselected slots and consume adjacent spans.
    The general replay reader still handles all scalar columns. -/
def read (w : Window) : Column → List Cell
  | .list s cw child =>
    let data := Replay.read cw child
    consume s w.offset (data.drop (s.boundary w.offset)) w.length
  | c => Replay.read w c

theorem read_correct (c : Column) (w : Window) (h : c.WellFormed w) :
    read w c = w.collect c.row := by
  cases c with
  | list s cw child =>
    rw [read, Column.collect_eq_logical h]
    rw [Column.WellFormed] at h
    rw [Replay.read_correct child cw h.2, Column.collect_eq_logical h.2]
    exact consume_eq _ _ _ _ _ h.1
  | _ => exact Replay.read_correct _ _ h

def block (c : Checked) (cells : List Cell)
    (h : read c.view.window c.view.column = cells) : Replay.Block :=
  ⟨c, cells, (Replay.read_correct _ _ c.wf).trans ((read_correct _ _ c.wf).symm.trans h)⟩

/-- Slicing the parent keeps original offsets and selects whole requests. -/
theorem slice {s : Segments} {cw w : Window} {child : Column}
    (h : (Column.list s cw child).WellFormed w) (start count : Nat) :
    read (w.slice start count) (.list s cw child) =
      ((read w (.list s cw child)).drop start).take count := by
  rw [read_correct _ _ (h.inside (w.slice_inside start count)),
    read_correct _ _ h, Window.collect_slice]

/-- A token window is a physical slice of the existing child. The
    operation also handles an empty generation or a cut past the end. -/
theorem token_slice {cw : Window} {child : Column} (h : child.WellFormed cw)
    (s : Segments) (i start count : Nat) :
    let span := s.span i
    ((cw.slice span.offset span.length).slice start count).collect child.row =
      ((((child.logical cw).drop span.offset).take span.length).drop start).take count := by
  simp only [Window.collect_slice, Column.collect_eq_logical h]

/-- A valid parent exposes exactly its offset-delimited child window. -/
theorem request_at {s : Segments} {cw : Window} {child : Column} {i : Nat}
    (h : child.WellFormed cw) (present : s.validity.valid i) :
    let span := s.span i
    (Column.list s cw child).row i =
      .list (((child.logical cw).drop span.offset).take span.length) := by
  simp only [Column.row, present, Window.collect_slice, Column.collect_eq_logical h, ite_true]

/-- Translate a request-relative token index to the child buffer. The
    request offset lives in the list offsets, the child has its own base. -/
def physicalIndex (s : Segments) (cw : Window) (i k : Nat) :=
  cw.offset + (s.span i).offset + k

theorem child_at {s : Segments} {cw w : Window} {i k : Nat} {child : Column}
    (h : (Column.list s cw child).WellFormed w) (hi : w.Contains i)
    (hk : k < (s.span i).length) :
    let span := s.span i
    cw.Contains (physicalIndex s cw i k) ∧
      (((child.logical cw).drop span.offset).take span.length)[k]? =
        some (child.row (physicalIndex s cw i k)) := by
  rw [Column.WellFormed] at h
  have bound := h.1.data_address hi hk
  constructor
  · simp only [physicalIndex, Window.Contains, Window.stop]; omega
  · rw [← Column.collect_eq_logical h.2, List.getElem?_take, ite_eq_left hk, List.getElem?_drop,
      List.getElem?_eq_getElem (by simpa using bound), Window.getElem_collect]
    simp [physicalIndex, Nat.add_assoc]

theorem byte_range {s : Segments} {cw w : Window} {i k : Nat}
    {valid : Bitmap} {data : ByteArray}
    (h : (Column.list s cw (.integer valid .w32 true data)).WellFormed w)
    (hi : w.Contains i) (hk : k < (s.span i).length) :
    (physicalIndex s cw i k + 1) * 4 ≤ data.size := by
  have index := (child_at h hi hk).1
  rw [Column.WellFormed, Column.WellFormed] at h
  exact Nat.le_trans (Nat.mul_le_mul_right _ index.2) h.2.2

end Arrow.Tokens

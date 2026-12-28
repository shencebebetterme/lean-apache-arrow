import Arrow.PanelOrder

/-! Split a keyed Arrow table into paired ID / prediction views, deliver
    those pieces in any order, and reassemble metadata. The two columns
    inside a piece can have entirely different Arrow chunk boundaries. -/

namespace Arrow.Delivery

open Keyed

def Rectangular (x : Table) := x.ids.length = x.values.length

def view (x : Table) (start count : Nat) : Table :=
  ⟨x.ids.slice [⟨start, count⟩], x.values.slice [⟨start, count⟩]⟩

private theorem logical_length (x : Chunked) : x.logical.length = x.length := by
  rw [← x.decode_eq_logical, x.length_decode]

theorem rectangular_view {x : Table} (h : Rectangular x) (start count : Nat) :
    Rectangular (view x start count) := by
  unfold Rectangular at *
  simp [view, Chunked.slice_length, Plan.logical, logical_length, h]

theorem entries_view (x : Table) (start count : Nat) :
    (view x start count).logical.entries = (x.logical.entries.drop start).take count := by
  rw [← (view x start count).decode_eq]
  simp only [Rows.entries, Rows.keys, Table.decode, Table.logical, view,
    Chunked.slice_correct, Plan.logical, List.foldl_cons, List.foldl_nil,
    List.map_take, List.map_drop, List.zip_eq_zipWith,
    List.take_zipWith, List.drop_zipWith]

/-- Always retain the last remainder. Zero and oversized requests are safe. -/
def pieces (x : Table) : List Nat → List Table
  | [] => [x]
  | n :: ns => view x 0 n :: pieces (view x n x.ids.length) ns

theorem storage (x : Table) (sizes : List Nat) :
    ∀ y ∈ pieces x sizes, y.ids.storage = x.ids.storage ∧ y.values.storage = x.values.storage := by
  induction sizes generalizing x with
  | nil => simp [pieces]
  | cons n ns ih =>
    rw [pieces, List.forall_mem_cons]
    constructor
    · simp [view, Chunked.same_storage]
    · intro y hy
      simpa only [view, Chunked.same_storage] using ih _ y hy

theorem rectangular_pieces {x : Table} (h : Rectangular x) (sizes : List Nat) :
    ∀ y ∈ pieces x sizes, Rectangular y := by
  induction sizes generalizing x with
  | nil => simp [pieces, h]
  | cons n ns ih =>
    rw [pieces, List.forall_mem_cons]
    exact ⟨rectangular_view h _ _, ih (rectangular_view h _ _)⟩

theorem coverage (x : Table) (sizes : List Nat) :
    (pieces x sizes).flatMap (fun p => p.logical.entries) = x.logical.entries := by
  induction sizes generalizing x with
  | nil => simp [pieces]
  | cons n ns ih =>
    have bound : (x.logical.entries.drop n).length ≤ x.ids.length := by
      simp only [List.length_drop, Rows.entries, List.length_zip, Rows.keys,
        List.length_map, Table.logical, logical_length]
      omega
    rw [pieces, List.flatMap_cons, ih, entries_view, entries_view, List.drop_zero,
      List.take_of_length_le bound, List.take_append_drop]

def stack (parts : List Table) : Table :=
  ⟨⟨parts.flatMap (fun x => x.ids.parts)⟩, ⟨parts.flatMap (fun x => x.values.parts)⟩⟩

theorem entries_stack {xs : List Table} (h : ∀ p ∈ xs, Rectangular p) :
    (stack xs).logical.entries = xs.flatMap (fun p => p.logical.entries) := by
  induction xs with
  | nil => simp [stack, Table.logical, Rows.entries, Rows.keys, Chunked.logical]
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    have len : x.logical.keys.length = x.logical.values.length := by
      simp [Rows.keys, Table.logical, logical_length, show x.ids.length = x.values.length from h.1]
    have keys : (stack (x :: xs)).logical.keys = x.logical.keys ++ (stack xs).logical.keys := by
      simp [stack, Table.logical, Rows.keys, Chunked.logical]
    have values : (stack (x :: xs)).logical.values = x.logical.values ++ (stack xs).logical.values := by
      simp [stack, Table.logical, Chunked.logical]
    rw [List.flatMap_cons, ← ih h.2, Rows.entries, keys, values, List.zip_append len]
    rfl

/-- The two columns of each piece must travel together. -/
def Delivered (x y : Table) : Prop :=
  Rectangular x ∧ ∃ sizes arrival, (pieces x sizes).Perm arrival ∧ stack arrival = y

theorem Delivered.pairs {x y : Table} (h : Delivered x y) :
    x.logical.entries.Perm y.logical.entries := by
  obtain ⟨valid, sizes, order, perm, rfl⟩ := h
  have ok : ∀ p ∈ order, Rectangular p :=
    fun p hp => rectangular_pieces valid _ p (perm.mem_iff.mpr hp)
  rw [entries_stack ok, ← coverage x sizes, List.flatMap_def, List.flatMap_def]
  exact (perm.map _).flatten

/-- Repartition and reorder each model and each run independently. The
    answer key fixes question order across the two successful joins. -/
theorem invariant {g : Table} {ts us : List Panel.Track} {a b : Panel.Matrix}
    (left : Panel.Exact g ts a) (right : Panel.Exact g us b)
    (width : ts.length = us.length)
    (sent : ∀ (j : Nat) (t u : Panel.Track), ts[j]? = some t → us[j]? = some u →
      Delivered t.baseline u.baseline ∧ Delivered t.candidate u.candidate) :
    Panel.logical a = Panel.logical b := by
  apply left.invariant right rfl
  refine ⟨width, ?_⟩
  intro j t u ht hu
  obtain ⟨x, y⟩ := sent j t u ht hu
  exact ⟨x.pairs, y.pairs⟩

end Arrow.Delivery

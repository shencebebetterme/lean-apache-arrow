import Arrow.Delivery

/-! Preserve acceptance as well as the decisions. Both sides check their
    actual IDs, including non-integer and null cells before key decoding.
    No assumption that the second join succeeds is needed. -/

namespace Arrow.Delivery

open Keyed

theorem raw_ids (x : Table) (sizes : List Nat) :
    (pieces x sizes).flatMap (fun p => p.logical.ids) = x.logical.ids := by
  have viewIds (p : Table) (start count : Nat) :
      (view p start count).logical.ids = (p.logical.ids.drop start).take count := by
    rw [← (view p start count).decode_eq]
    simp [view, Table.decode, Table.logical, Chunked.slice_correct, Plan.logical]
  induction sizes generalizing x with
  | nil => simp [pieces]
  | cons n ns ih =>
    have len : x.logical.ids.length = x.ids.length := by
      simp [Table.logical, ← Chunked.decode_eq_logical, Chunked.length_decode]
    have bound : (x.logical.ids.drop n).length ≤ x.ids.length := by
      rw [List.length_drop, len]; exact Nat.sub_le ..
    rw [pieces, List.flatMap_cons, ih, viewIds, viewIds, List.drop_zero,
      List.take_of_length_le bound, List.take_append_drop]

private theorem stacked_ids (xs : List Table) :
    (stack xs).logical.ids = xs.flatMap (fun p => p.logical.ids) := by
  simp [stack, Table.logical, Chunked.logical, List.flatMap_assoc]

private theorem stacked_values (xs : List Table) :
    (stack xs).logical.values = xs.flatMap (fun p => p.logical.values) := by
  simp [stack, Table.logical, Chunked.logical, List.flatMap_assoc]

private theorem logical_rect {x : Table} (h : Rectangular x) :
    x.logical.ids.length = x.logical.values.length := by
  simpa [Table.logical, ← Chunked.decode_eq_logical, Chunked.length_decode, Rectangular] using h

theorem Delivered.ids {x y : Table} (h : Delivered x y) :
    x.logical.ids.Perm y.logical.ids := by
  obtain ⟨_, sizes, _, perm, rfl⟩ := h
  rw [stacked_ids, ← raw_ids x sizes, List.flatMap_def, List.flatMap_def]
  exact (perm.map _).flatten

theorem Delivered.rect {x y : Table} (h : Delivered x y) :
    y.logical.ids.length = y.logical.values.length := by
  obtain ⟨valid, sizes, order, perm, rfl⟩ := h
  rw [stacked_ids, stacked_values, List.length_flatMap, List.length_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  exact logical_rect (rectangular_pieces valid sizes _ (perm.mem_iff.mpr hp))

private theorem transport {g x y : Rows}
    (p : x.ids.Perm y.ids) (rect : y.ids.length = y.values.length)
    (v : Compatible g x) : Compatible g y := by
  have keys : x.keys.Perm y.keys := p.map _
  refine ⟨v.expected, ⟨rect, ?_, keys.nodup_iff.mp v.candidate.unique⟩, v.sameKeys.trans keys⟩
  rw [Rows.keys, List.map_map]
  conv => lhs; rw [← List.map_id y.ids]
  apply List.map_congr_left
  intro id mem
  have hx := p.mem_iff.mpr mem
  rw [v.candidate.integers] at hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  rfl

theorem Delivered.compatible {g : Rows} {x y : Table} (h : Delivered x y) :
    Compatible g x.logical ↔ Compatible g y.logical :=
  ⟨transport h.ids h.rect, transport h.ids.symm (logical_rect h.1)⟩

structure DeliveredTracks (ts us : List Panel.Track) : Prop where
  width : ts.length = us.length
  sent : ∀ (j : Nat) (t u : Panel.Track), ts[j]? = some t → us[j]? = some u →
    Delivered t.baseline u.baseline ∧ Delivered t.candidate u.candidate

theorem DeliveredTracks.accepted {ts us : List Panel.Track} (h : DeliveredTracks ts us) (g : Table) :
    (∃ a, Panel.join g ts = some a) ↔ (∃ b, Panel.join g us = some b) := by
  rw [Panel.join_iff, Panel.join_iff]
  constructor
  · intro valid u hu
    obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp hu
    have bound : j < ts.length := h.width.symm ▸ (List.getElem?_eq_some_iff.mp found).choose
    obtain ⟨l, r⟩ := h.sent j _ _ (List.getElem?_eq_getElem bound) found
    obtain ⟨x, y⟩ := valid _ (List.getElem_mem bound)
    exact ⟨l.compatible.mp x, r.compatible.mp y⟩
  · intro valid t ht
    obtain ⟨j, found⟩ := List.mem_iff_getElem?.mp ht
    have bound : j < us.length := h.width ▸ (List.getElem?_eq_some_iff.mp found).choose
    obtain ⟨l, r⟩ := h.sent j _ _ found (List.getElem?_eq_getElem bound)
    obtain ⟨x, y⟩ := valid _ (List.getElem_mem bound)
    exact ⟨l.compatible.mpr x, r.compatible.mpr y⟩

/-- Every independent paired-batch delivery preserves the entire logical
    result of the join, including rejection of incomplete or duplicate IDs. -/
theorem DeliveredTracks.join_eq {ts us : List Panel.Track} (h : DeliveredTracks ts us) (g : Table) :
    (Panel.join g ts).map Panel.logical = (Panel.join g us).map Panel.logical := by
  cases left : Panel.join g ts with
  | none =>
    cases right : Panel.join g us with
    | none => rfl
    | some b =>
      obtain ⟨_, ok⟩ := (h.accepted g).mpr ⟨b, right⟩
      rw [left] at ok
      contradiction
  | some a =>
    obtain ⟨b, right⟩ := (h.accepted g).mp ⟨a, left⟩
    rw [right, Option.map_some, Option.map_some]
    exact congrArg some (invariant (Panel.exact_join left) (Panel.exact_join right) h.width h.sent)

end Arrow.Delivery

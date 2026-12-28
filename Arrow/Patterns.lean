import Arrow.PanelReplay

/-! Audit the IDs behind every row of a cross-model GROUP BY. One level
    of the tree consumes one model's event. Keys absent from the result
    must select no questions, even when they are never materialized. -/

namespace Arrow.Panel.Replay

abbrev Signature := List Event

def Question.events (q : Question) : Signature :=
  q.decisions.map fun decision => (q.vote decision).event

theorem Question.Valid.events {n : Nat} {q : Question} (h : q.Valid n) :
    q.decisions.map Decision.claimed = q.events := by
  apply List.map_congr_left
  intro v hv
  exact ((event_iff _ _).mpr (h.2.2.2.2.2 v hv).2.2).symm

def selected (rows : List Question) (events : Signature) : List Nat :=
  rows.filterMap fun q => if q.events = events then some q.id else none

inductive Groups where
  | empty
  | ids (keys : List Nat)
  | branch (retained missed gain loss replacement : Groups)
  deriving Repr

namespace Groups

def lookup : Signature → Groups → List Nat
  | [], .ids keys => keys
  | .retained :: ks, .branch t _ _ _ _ => lookup ks t
  | .missed :: ks, .branch _ t _ _ _ => lookup ks t
  | .gain :: ks, .branch _ _ t _ _ => lookup ks t
  | .loss :: ks, .branch _ _ _ t _ => lookup ks t
  | .replacement :: ks, .branch _ _ _ _ t => lookup ks t
  | _, _ => []

abbrev Item := Signature × Nat

def matching (xs : List Item) (events : Signature) : List Nat :=
  xs.filterMap fun x => if x.1 = events then some x.2 else none

def peel (k : Event) (xs : List Item) : List Item :=
  xs.filterMap fun (events, id) =>
    match events with
    | [] => none
    | h :: rest => if h = k then some (rest, id) else none

private theorem matching_peel (xs : List Item) (k : Event) (ks : Signature) :
    matching (peel k xs) ks = matching xs (k :: ks) := by
  induction xs with
  | nil => rfl
  | cons item xs ih =>
    rcases item with ⟨_ | ⟨h, rest⟩, id⟩
    · simpa [matching, peel] using ih
    · by_cases eq : h = k <;> by_cases tail : rest = ks <;>
        simpa [matching, peel, eq, tail, List.filterMap_cons] using ih

/-- Empty branches need no work at deeper levels. -/
def build : Nat → List Item → Groups
  | 0, xs => .ids (matching xs [])
  | _ + 1, [] => .empty
  | n + 1, xs =>
      .branch (build n (peel .retained xs)) (build n (peel .missed xs))
        (build n (peel .gain xs)) (build n (peel .loss xs))
        (build n (peel .replacement xs))

theorem lookup_build (xs : List Item) (ks : Signature) :
    lookup ks (build ks.length xs) = matching xs ks := by
  induction ks generalizing xs with
  | nil => rfl
  | cons k ks ih =>
    cases xs with
    | nil => cases k <;> rfl
    | cons x xs => cases k <;> simp [List.length_cons, build, lookup, ih, matching_peel]

def ofRows (models : Nat) (rows : List Question) : Groups :=
  build models (rows.map fun q => (q.decisions.map Decision.claimed, q.id))

/-- Select by the transitions computed from the actual answer key and votes.
    The conclusion also applies to any absent combination of model events. -/
theorem exact_ids {n lo hi size : Nat} {b : Block} {groups : Groups}
    (h : Verified n lo hi size b)
    (same : ofRows n b.rows = groups) (events : Signature) (width : events.length = n) :
    lookup events groups = selected b.rows events := by
  have labels : b.rows.map (fun q => (q.decisions.map Decision.claimed, q.id)) =
      b.rows.map (fun q => (q.events, q.id)) := by
    apply List.map_congr_left
    intro q hq
    rw [(h.transitions q hq).events]
  rw [← same, ofRows, labels, ← width, lookup_build]
  simp [matching, selected, List.filterMap_map, Function.comp_def]

def equal : Groups → Groups → Bool
  | .empty, .empty => true
  | .ids xs, .ids ys => xs == ys
  | .branch a b c d e, .branch v w x y z =>
      equal a v && equal b w && equal c x && equal d y && equal e z
  | _, _ => false

theorem equal_iff (a b : Groups) : equal a b ↔ a = b := by
  induction a generalizing b with
  | empty => cases b <;> simp [equal]
  | ids xs => cases b <;> simp [equal]
  | branch _ _ _ _ _ ha hb hc hd he =>
    cases b <;> simp [equal, ha, hb, hc, hd, he, and_assoc]

end Groups

end Arrow.Panel.Replay

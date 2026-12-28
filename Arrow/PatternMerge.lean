import Arrow.Patterns

/-! A proof can build the index separately for each block and concatenate
    the ID lists at matching leaves. Wide panels avoid a single reduction
    over every row and model. -/

namespace Arrow.Panel.Replay.Groups

def merge : Groups → Groups → Groups
  | .empty, t => t
  | t, .empty => t
  | .ids xs, .ids ys => .ids (xs ++ ys)
  | .branch a b c d e, .branch v w x y z =>
      .branch (merge a v) (merge b w) (merge c x) (merge d y) (merge e z)
  | _, _ => .empty

private theorem peel_append (k : Event) (xs ys : List Item) :
    peel k (xs ++ ys) = peel k xs ++ peel k ys := by simp [peel]

private theorem branch_nonempty (n : Nat) {xs : List Item} (pos : xs ≠ []) :
    build (n + 1) xs = .branch (build n (peel .retained xs)) (build n (peel .missed xs))
      (build n (peel .gain xs)) (build n (peel .loss xs))
      (build n (peel .replacement xs)) := by
  cases xs <;> first | contradiction | rfl

theorem build_append (n : Nat) (xs ys : List Item) :
    build n (xs ++ ys) = merge (build n xs) (build n ys) := by
  induction n generalizing xs ys with
  | zero => simp [build, matching, merge]
  | succ n ih =>
    by_cases x : xs = []
    · simp [x, build, merge]
    by_cases y : ys = []
    · rw [y, List.append_nil, build, branch_nonempty n x]
      rfl
    rw [branch_nonempty n (xs := xs ++ ys) (by simp [x]), branch_nonempty n x, branch_nonempty n y]
    simp only [peel_append, ih, merge]

theorem combine {n : Nat} {a b : Block} {x y : Groups}
    (ha : ofRows n a.rows = x) (hb : ofRows n b.rows = y) :
    ofRows n (a.concat b).rows = merge x y := by
  rw [← ha, ← hb]
  simp [ofRows, Block.concat, build_append]

def hit (n : Nat) (index : Groups) (id slot : Nat) : Prop :=
  ∃ events : Signature, events.length = n ∧ id ∈ lookup events index ∧
    (events[slot]?).any Event.changed

/-- Count the individual differences directly from the choices. -/
def changeCount (rows : List Question) : Nat :=
  (rows.map fun q => q.decisions.countP (fun d => decide (d.baseline ≠ d.candidate))).sum

theorem changeCount_concat {a b : Block} {x y : Nat}
    (ha : changeCount a.rows = x) (hb : changeCount b.rows = y) :
    changeCount (a.concat b).rows = x + y := by
  rw [← ha, ← hb]
  simp [Block.concat, changeCount]

private theorem changes_iff (q : Question) (slot : Nat) :
    (q.events[slot]?).any Event.changed ↔
      ∃ d, q.decisions[slot]? = some d ∧ d.baseline ≠ d.candidate := by
  cases h : q.decisions[slot]? <;>
    simp [Question.events, List.getElem?_map, h, changed_iff, Question.vote]
  constructor <;> intro bad eq <;> apply bad <;> omega

private theorem selected_iff (rows : List Question) (events : Signature) (id : Nat) :
    id ∈ selected rows events ↔ ∃ q ∈ rows, q.events = events ∧ q.id = id := by
  simp [selected, List.mem_filterMap]

/-- A question and model slot occurs in a changed event group exactly
    when the two actual choices at that position differ. -/
theorem exact_changes {n lo hi size : Nat} {b : Block} {groups : Groups}
    (h : Verified n lo hi size b) (same : ofRows n b.rows = groups) (id slot : Nat) :
    hit n groups id slot ↔ ∃ q ∈ b.rows, q.id = id ∧
      ∃ d, q.decisions[slot]? = some d ∧ d.baseline ≠ d.candidate := by
  constructor
  · rintro ⟨events, len, mem, diff⟩
    rw [exact_ids h same _ len, selected_iff] at mem
    obtain ⟨q, hq, rfl, key⟩ := mem
    exact ⟨q, hq, key, (changes_iff q slot).mp diff⟩
  · rintro ⟨q, hq, key, diff⟩
    have len : q.events.length = n := by simp [Question.events, (h.transitions _ hq).1]
    refine ⟨q.events, len, ?_, (changes_iff q slot).mpr diff⟩
    rw [exact_ids h same _ len, selected_iff]
    exact ⟨q, hq, rfl, key⟩

end Arrow.Panel.Replay.Groups

import Arrow.Panel

/-! Distinguish a changed decision from a changed correctness bit. A change
    from one incorrect answer to another is invisible to accuracy checks. -/

namespace Arrow.Panel

inductive Event where
  | retained      -- correct on both sides
  | missed        -- unchanged incorrect choice
  | gain          -- became correct
  | loss          -- became incorrect
  | replacement   -- changed to a different incorrect choice
  deriving DecidableEq, Repr

def Vote.event (v : Vote) : Event :=
  if v.baseline.equal v.gold then
    if v.candidate.equal v.gold then .retained else .loss
  else if v.candidate.equal v.gold then .gain
  else if v.baseline.equal v.candidate then .missed else .replacement

def describes (v : Vote) : Event → Prop
  | .retained => v.baseline = v.gold ∧ v.candidate = v.gold
  | .missed => v.baseline ≠ v.gold ∧ v.baseline = v.candidate
  | .gain => v.baseline ≠ v.gold ∧ v.candidate = v.gold
  | .loss => v.baseline = v.gold ∧ v.candidate ≠ v.gold
  | .replacement => v.baseline ≠ v.gold ∧ v.candidate ≠ v.gold ∧ v.baseline ≠ v.candidate

theorem event_iff (v : Vote) (k : Event) : v.event = k ↔ describes v k := by
  unfold Vote.event
  repeat' split
  all_goals cases k <;> simp_all [Cell.equal_iff, describes] <;> grind

def Event.changed : Event → Bool
  | .missed | .retained => false
  | _ => true

theorem changed_iff (v : Vote) : v.event.changed ↔ v.baseline ≠ v.candidate := by
  have h := (event_iff v v.event).mp rfl
  revert h
  cases v.event <;> simp [Event.changed, describes] <;> grind

def mixed (row : List Vote) : Bool :=
  row.any (fun v => v.event.changed) && row.any (fun v => !v.event.changed)

def opposite (row : List Vote) : Bool :=
  row.any (fun v => decide (v.event = .gain)) && row.any (fun v => decide (v.event = .loss))

def unanimous (read : Vote → Cell) : List Vote → Bool
  | [] => true
  | v :: vs => vs.all (fun w => (read w).equal (read v))

theorem mixed_iff (row : List Vote) :
    mixed row ↔ (∃ v ∈ row, v.baseline ≠ v.candidate) ∧ (∃ w ∈ row, w.baseline = w.candidate) := by
  simp [mixed, List.any_eq_true, changed_iff, ← Bool.not_eq_true]

theorem opposite_iff (row : List Vote) : opposite row ↔
    (∃ v ∈ row, v.baseline ≠ v.gold ∧ v.candidate = v.gold) ∧
    (∃ w ∈ row, w.baseline = w.gold ∧ w.candidate ≠ w.gold) := by
  simp [opposite, List.any_eq_true, event_iff, describes]

theorem unanimous_iff (read : Vote → Cell) (row : List Vote) :
    unanimous read row ↔ ∀ v ∈ row, ∀ w ∈ row, read v = read w := by
  cases row with
  | nil => simp [unanimous]
  | cons v vs =>
    simp only [unanimous, List.all_eq_true, Cell.equal_iff, List.mem_cons]
    constructor
    · intro same x hx y hy
      have all (z : Vote) (hz : z = v ∨ z ∈ vs) : read z = read v := by
        rcases hz with rfl | mem
        · rfl
        · exact same _ mem
      exact (all x hx).trans (all y hy).symm
    · exact fun h w hw => h w (.inr hw) v (.inl rfl)

/-- On a real joined question an accuracy gain for one model and loss
    for another force disagreement both before and after the change. -/
theorem Exact.opposite_disagrees {g : Keyed.Table} {ts : List Track} {m : Matrix}
    (h : Exact g ts m) {i : Nat} {row : List Vote} (line : m[i]? = some row)
    (both : opposite row) :
    ¬ unanimous Vote.baseline row ∧ ¬ unanimous Vote.candidate row := by
  obtain ⟨⟨v, hv, wrong, now⟩, ⟨w, hw, thenCorrect, nowWrong⟩⟩ := (opposite_iff row).mp both
  have same := (h.common line hv hw).2
  rw [unanimous_iff, unanimous_iff]
  exact ⟨fun agree => wrong ((agree v hv w hw).trans (thenCorrect.trans same.symm)),
    fun agree => nowWrong ((agree w hw v hv).trans (now.trans same))⟩

inductive Agreement where
  | sameChoice | newChoice | split | converged | neither
  deriving DecidableEq, Repr

structure Outcome where
  changed : Nat
  mixed : Bool
  opposite : Bool
  before : Bool
  after : Bool
  agreement : Agreement
  deriving DecidableEq, Repr

def outcome (row : List Vote) : Outcome :=
  let changed := row.countP (fun v => v.event.changed)
  let before := unanimous Vote.baseline row
  let after := unanimous Vote.candidate row
  let mode := if before then
      if after then (if changed = 0 then Agreement.sameChoice else .newChoice) else .split
    else if after then .converged else .neither
  ⟨changed, mixed row, opposite row, before, after, mode⟩

theorem outcome_stable (row : List Vote) :
    (outcome row).changed = 0 ↔ ∀ v ∈ row, v.baseline = v.candidate := by
  simp [outcome, List.countP_eq_zero, changed_iff]

theorem outcome_all (row : List Vote) :
    (outcome row).changed = row.length ↔ ∀ v ∈ row, v.baseline ≠ v.candidate := by
  simp [outcome, List.countP_eq_length, changed_iff]

theorem new_choice_iff (row : List Vote) :
    (outcome row).agreement = .newChoice ↔
    unanimous Vote.baseline row ∧ unanimous Vote.candidate row ∧
      ∃ v ∈ row, v.baseline ≠ v.candidate := by
  have flip : row.countP (fun v => v.event.changed) ≠ 0 ↔
      ∃ v ∈ row, v.baseline ≠ v.candidate := by
    rw [← Nat.pos_iff_ne_zero, List.countP_pos_iff]
    simp only [changed_iff]
  rw [← flip]
  cases a : unanimous Vote.baseline row <;> cases b : unanimous Vote.candidate row <;>
    simp [outcome, a, b]

/-- A unanimous move to another single answer forces every model to switch. -/
theorem new_choice_all {row : List Vote} (moved : (outcome row).agreement = .newChoice) :
    (outcome row).changed = row.length := by
  obtain ⟨pre, post, v, member, diff⟩ := (new_choice_iff row).mp moved
  apply (outcome_all row).mpr
  intro w hw same
  exact diff (((unanimous_iff _ _).mp pre v member w hw).trans
    (same.trans ((unanimous_iff _ _).mp post w hw v member)))

end Arrow.Panel

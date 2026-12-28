import Arrow.Consensus

/-! Evaluate a uniform model configuration across a labeled panel.
    A plan names the model slots that switch back to their reference
    configuration. The input for each slot is a measured pair of answers.
    No assumption relates the model internals or the deployment costs. -/

namespace Arrow.Panel.Replay.Rollout

abbrev Plan := List Nat

/-- Keep only the measurements used by the policy. -/
structure Input where
  id : Nat
  gold : Nat
  answers : List (Nat × Nat)
  deriving DecidableEq

def project (q : Question) : Input :=
  ⟨q.id, q.gold, q.decisions.map fun d => (d.baseline, d.candidate)⟩

def choose (p : Plan) (x : (Nat × Nat) × Nat) : Nat :=
  if x.2 ∈ p then x.1.1 else x.1.2

def Risk (p : Plan) (r : Input) : Prop :=
  ∃ c, c ≠ r.gold ∧ (∀ x ∈ r.answers.zipIdx, choose p x = c) ∧
    ∃ a ∈ r.answers, a.1 ≠ c

def alarm (p : Plan) (r : Input) : Bool :=
  r.answers.any fun a =>
    decide (a.1 ≠ a.2) && decide (a.2 ≠ r.gold) &&
      r.answers.zipIdx.all (fun x => decide (choose p x = a.2))

private theorem indexed {a : Nat × Nat} {r : Input} (mem : a ∈ r.answers) :
    ∃ i, (a, i) ∈ r.answers.zipIdx := by
  simpa [List.mem_zipIdx_iff_getElem?] using List.mem_iff_getElem?.mp mem

theorem alarm_iff (p : Plan) (r : Input) : alarm p r ↔ Risk p r := by
  simp only [alarm, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, mem, ⟨changed, wrong⟩, same⟩
    exact ⟨_, wrong, same, a, mem, changed⟩
  · rintro ⟨c, wrong, same, a, mem, changed⟩
    obtain ⟨i, atSlot⟩ := indexed mem
    have equal := same _ atSlot
    have eq : a.2 = c := by
      unfold choose at equal
      split at equal
      · contradiction
      · exact equal
    clear equal
    subst c
    exact ⟨a, mem, ⟨changed, wrong⟩, same⟩

/-- The default rollout is exactly the existing consensus gate. -/
theorem default_iff (q : Question) : Risk [] (project q) ↔ q.NewWrong := by
  rw [← alarm_iff]
  simp only [alarm, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, mem, ⟨changed, wrong⟩, same⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp mem
    refine ⟨_, wrong, ?_, d, hd, changed⟩
    intro e he
    obtain ⟨i, atSlot⟩ := indexed (r := project q) (List.mem_map_of_mem he)
    simpa [choose] using same _ atSlot
  · rintro ⟨c, wrong, same, d, hd, changed⟩
    refine ⟨(d.baseline, d.candidate), List.mem_map_of_mem hd,
      ⟨by simpa [same d hd] using changed, by simpa [project, same d hd] using wrong⟩, ?_⟩
    intro x hx
    have h : x.1 ∈ (project q).answers :=
      List.mem_iff_getElem?.mpr ⟨_, List.mem_zipIdx_iff_getElem?.mp hx⟩
    obtain ⟨e, he, eq⟩ := List.mem_map.mp h
    simp [choose, ← eq, same _ he, same _ hd]

/-- A new unanimous error can only select a wrong label that is available
    from each model and differs from the reference for at least one. -/
def possible (r : Input) : Bool :=
  r.answers.any fun a =>
    decide (a.1 ≠ a.2) && decide (a.2 ≠ r.gold) &&
      r.answers.all (fun b => decide (b.1 = a.2 ∨ b.2 = a.2))

theorem alarm_possible {p : Plan} {r : Input} (hit : alarm p r) : possible r := by
  simp only [alarm, possible, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at *
  obtain ⟨a, ha, bad, same⟩ := hit
  refine ⟨a, ha, bad, ?_⟩
  intro b hb
  obtain ⟨i, slot⟩ := indexed hb
  have eq := same _ slot
  unfold choose at eq
  split at eq <;> first | exact Or.inl eq | exact Or.inr eq

def ids (p : Plan) (xs : List Input) : List Nat :=
  xs.filterMap fun r => if alarm p r then some r.id else none

theorem ids_iff (p : Plan) (xs : List Input) (id : Nat) :
    id ∈ ids p xs ↔ ∃ r ∈ xs, Risk p r ∧ r.id = id := by
  simp [ids, List.mem_filterMap, alarm_iff]

/-- The projection is shared by every policy, including policies never
    tried during collection of the measurements. -/
theorem filter_ids (p : Plan) (xs : List Input) :
    ids p (xs.filter possible) = ids p xs := by
  rw [ids, List.filterMap_filter, ids]
  apply congrArg (fun f : Input → Option Nat => xs.filterMap f)
  funext r
  cases h : alarm p r <;> simp
  exact alarm_possible h

/-- Ignore duplicate slots, out-of-range indices and list order. -/
def normalize (n : Nat) (p : Plan) : Plan :=
  (List.range n).filter (fun i => decide (i ∈ p))

theorem mem_normalize (n i : Nat) (p : Plan) : i ∈ normalize n p ↔ i < n ∧ i ∈ p := by
  simp [normalize]

private theorem normalize_alarm (p : Plan) (r : Input) {n : Nat} (width : r.answers.length = n) :
    alarm (normalize n p) r = alarm p r := by
  have same (x : (Nat × Nat) × Nat) (hx : x ∈ r.answers.zipIdx) :
      choose (normalize n p) x = choose p x := by
    obtain ⟨a, i⟩ := x
    have lt : i < n := by simpa [width] using (List.mem_zipIdx hx).2.1
    simp [choose, mem_normalize, lt]
  rw [Bool.eq_iff_iff, alarm_iff, alarm_iff]
  constructor
  · rintro ⟨c, wrong, all, changed⟩
    exact ⟨c, wrong, fun x hx => (same x hx).symm.trans (all x hx), changed⟩
  · rintro ⟨c, wrong, all, changed⟩
    exact ⟨c, wrong, fun x hx => (same x hx).trans (all x hx), changed⟩

theorem normalize_ids {n lo hi size : Nat} {b : Block} (h : Verified n lo hi size b) (p : Plan) :
    ids (normalize n p) (b.rows.map project) = ids p (b.rows.map project) := by
  have eq (r : Input) (hr : r ∈ b.rows.map project) : r.answers.length = n := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    simp [project, (h.transitions q hq).1]
  generalize b.rows.map project = xs at eq ⊢
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    have w := eq r (by simp)
    have tail := ih fun x hx => eq x (by simp [hx])
    simp only [ids, List.filterMap_cons] at tail ⊢
    rw [normalize_alarm p r w, tail]

/-- All models are selected independently, once per deployment. -/
def plans : Nat → List Plan
  | 0 => [[]]
  | n+1 => plans n ++ (plans n).map (· ++ [n])

theorem normalize_mem (n : Nat) (p : Plan) : normalize n p ∈ plans n := by
  induction n with
  | zero => simp [normalize, plans]
  | succ n ih =>
    have eq : normalize (n+1) p = normalize n p ++ (if n ∈ p then [n] else []) := by
      by_cases hn : n ∈ p <;> simp [normalize, List.range_succ, hn]
    rw [eq, plans, List.mem_append]
    split
    · exact .inr (List.mem_map.mpr ⟨_, ih, rfl⟩)
    · exact .inl (by simpa using ih)

private theorem normalized {n : Nat} {p : Plan} (hp : p ∈ plans n) : normalize n p = p := by
  induction n generalizing p with
  | zero => simp [plans] at hp; simp [hp, normalize]
  | succ n ih =>
    rw [plans, List.mem_append] at hp
    rcases hp with mem | mem
    · have eq := ih mem
      have lt (i) (hi : i ∈ p) : i < n := (mem_normalize n i p).mp (by rwa [eq]) |>.1
      have miss : n ∉ p := fun hn => Nat.lt_irrefl _ (lt _ hn)
      simp [normalize, List.range_succ, miss] at eq ⊢
      exact eq
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp mem
      have eq : normalize n (t ++ [n]) = t := by
        rw [← ih ht]
        unfold normalize
        apply List.filter_congr
        intro i hi
        have h := Nat.ne_of_lt (List.mem_range.mp hi)
        simp [h, List.mem_range.mp hi]
      rw [normalize, List.range_succ, List.filter_append]
      change normalize n (t ++ [n]) ++ _ = _
      simp [eq]

abbrev Table := List (Plan × List Nat)

def evaluate (n : Nat) (xs : List Input) : Table :=
  (plans n).map fun p => (p, ids p xs)

def passing (table : Table) : List Plan :=
  table.filterMap fun e => if e.2.isEmpty then some e.1 else none

def best (table : Table) : List Plan :=
  (passing table).filter fun p =>
    (passing table).all fun other => decide (p.length ≤ other.length)

def Clean (b : Block) (p : Plan) : Prop :=
  ids p (b.rows.map project) = []

def Optimal (n : Nat) (b : Block) (p : Plan) : Prop :=
  Clean b p ∧ ∀ other, Clean b other → (normalize n p).length ≤ (normalize n other).length

theorem evaluate_iff (n : Nat) (xs : List Input) (p : Plan) (hits : List Nat) :
    (p, hits) ∈ evaluate n (xs.filter possible) ↔ p ∈ plans n ∧ ids p xs = hits := by
  simp [evaluate, filter_ids]
  constructor
  · rintro ⟨_, listed, rfl, actual⟩
    exact ⟨listed, actual⟩
  · rintro ⟨listed, actual⟩
    exact ⟨_, listed, rfl, actual⟩

theorem passing_iff (n : Nat) (b : Block) (p : Plan) :
    p ∈ passing (evaluate n ((b.rows.map project).filter possible)) ↔
      p ∈ plans n ∧ Clean b p := by
  simp [passing, evaluate, List.mem_filterMap, filter_ids, Clean]

variable {n lo hi size : Nat} {b : Block}

/-- Every combination is covered, even if the caller supplies the model
    slots in another order or repeats one. -/
theorem table_iff (h : Verified n lo hi size b) (p : Plan) (hits : List Nat) :
    (normalize n p, hits) ∈ evaluate n ((b.rows.map project).filter possible) ↔
      ids p (b.rows.map project) = hits := by
  rw [evaluate_iff, normalize_ids h]
  exact and_iff_right (normalize_mem n p)

theorem clean_iff (h : Verified n lo hi size b) (p : Plan) :
    normalize n p ∈ passing (evaluate n ((b.rows.map project).filter possible)) ↔
      Clean b p := by
  rw [passing_iff, and_iff_right (normalize_mem n p), Clean, Clean, normalize_ids h]

/-- A minimum counts configured models, independently of model accuracy,
    execution cost and the order of the model list. -/
theorem optimal_iff (h : Verified n lo hi size b) (p : Plan) :
    normalize n p ∈ best (evaluate n ((b.rows.map project).filter possible)) ↔
      Optimal n b p := by
  rw [best, List.mem_filter, clean_iff h, Optimal]
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨ok, minimum⟩
    exact ⟨ok, fun other safe => minimum _ ((clean_iff h other).mpr safe)⟩
  · rintro ⟨ok, minimum⟩
    refine ⟨ok, fun other mem => ?_⟩
    obtain ⟨listed, clean⟩ := (passing_iff _ _ _).mp mem
    simpa only [normalized listed] using minimum other clean

theorem risk_at (h : Verified n lo hi size b) (p : Plan) (id : Nat) :
    (∃ hits, (normalize n p, hits) ∈ evaluate n ((b.rows.map project).filter possible) ∧ id ∈ hits) ↔
      ∃ q ∈ b.rows, q.id = id ∧ Risk p (project q) := by
  simp only [table_iff h]
  constructor
  · rintro ⟨_, rfl, mem⟩
    obtain ⟨r, hr, risk, eq⟩ := (ids_iff _ _ _).mp mem
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    exact ⟨q, hq, eq, risk⟩
  · rintro ⟨q, hq, eq, risk⟩
    exact ⟨_, rfl, (ids_iff _ _ _).mpr ⟨project q, List.mem_map_of_mem hq, risk, eq⟩⟩

theorem default_ids (xs : List Question) :
    ids [] (xs.map project) = wrongIds xs := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    simp only [List.map_cons, ids, wrongIds, List.filterMap_cons] at *
    have eq : alarm [] (project q) = q.newWrong := by
      rw [Bool.eq_iff_iff, alarm_iff, default_iff, Question.newWrong_iff]
    rw [eq, ih]
    rfl

end Arrow.Panel.Replay.Rollout

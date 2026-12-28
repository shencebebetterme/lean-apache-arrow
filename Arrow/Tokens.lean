import Arrow.TokenDiff

/-! Complete, ordered first-token diagnostics for a one-to-one request join.
    The definition compares logical rows and retains both physical row
    numbers from the validated gather. -/

namespace Arrow.Tokens

open Keyed

def event (p : Pair) : Option Witness :=
  let xs := values p.1.1.2
  let ys := values p.2.1.2
  if xs = ys then none else some (describe p xs ys)

def admissible (a : Alignment) : Bool :=
  a.pairs.all fun p => valid p.1.1.2 && valid p.2.1.2

def total (rows : List Cell) := (rows.map fun c => (values c).length).sum

structure Report where
  expectedCount : Nat
  actualCount : Nat
  changes : List Witness
  deriving Repr, DecidableEq

def Report.count (r : Report) (kind : Kind) : Nat :=
  r.changes.countP fun d => decide (d.kind = kind)

theorem Report.partition (r : Report) :
    r.count .substitution + r.count .earlyStop + r.count .extraSuffix = r.changes.length := by
  obtain ⟨_, _, changes⟩ := r
  simp only [count]
  induction changes with
  | nil => simp
  | cons d ds ih =>
    cases h : d.kind <;> simp [h] <;> omega

def summarize (a : Alignment) : Report :=
  ⟨total a.expected, total a.actual, a.pairs.filterMap event⟩

abbrev Result := Verdict × Report

def finish (a : Alignment) : Option Result :=
  if admissible a then some (a.verdict, summarize a) else none

def assess (x y : Rows) : Option Result :=
  match Keyed.align x y with
  | .error _ => none
  | .ok a => finish a

def check (x y : Table) : Option Result := assess x.decode y.decode

def Certified (x y : Rows) (v : Verdict) (r : Report) : Prop :=
  ∃ a, Aligned x y a ∧ admissible a ∧ a.verdict = v ∧ summarize a = r

/-- A token verdict contains the original ID-keyed comparison verbatim. -/
theorem checked {x y : Table} {v : Verdict} {r : Report}
    (ok : check x y = some (v, r)) : x.check y = some v := by
  unfold check assess at ok
  unfold Table.check Keyed.assess
  cases eq : Keyed.align x.decode y.decode with
  | error _ => simp [eq] at ok
  | ok a =>
    rw [eq] at ok
    change some a.verdict = some v
    change finish a = some (v, r) at ok
    unfold finish at ok
    split at ok
    · exact congrArg (fun p : Result => some p.1) (Option.some.inj ok)
    · contradiction

theorem certified {x y : Table} {v : Verdict} {r : Report}
    (ok : check x y = some (v, r)) : Certified x.logical y.logical v r := by
  unfold check assess at ok
  cases eq : Keyed.align x.decode y.decode with
  | error _ => simp [eq] at ok
  | ok a =>
    rw [eq] at ok
    change finish a = some (v, r) at ok
    unfold finish at ok
    split at ok
    · rename_i validRows
      exact ⟨a, Table.align_sound eq, validRows, Prod.mk.inj (Option.some.inj ok)⟩
    · contradiction

/-- The evidence refers to actual logical ID/token entries in both input
    tables, including sequences whose starting offsets differ. -/
def Sound (x y : Rows) (d : Witness) : Prop :=
  ∃ xs ys : List Nat,
    x.entries[d.row]? = some (d.id, encode xs) ∧
    y.entries[d.candidateRow]? = some (d.id, encode ys) ∧
    (∀ n ∈ xs, n < 2^31) ∧ (∀ n ∈ ys, n < 2^31) ∧ First d xs ys

private theorem event_some {p : Pair} {d : Witness} :
    event p = some d ↔
      values p.1.1.2 ≠ values p.2.1.2 ∧
      describe p (values p.1.1.2) (values p.2.1.2) = d := by
  unfold event
  dsimp only
  split <;> simp_all

private theorem pair_valid {a : Alignment} {p : Pair} (ok : admissible a)
    (hp : p ∈ a.pairs) : valid p.1.1.2 ∧ valid p.2.1.2 :=
  by simpa only [Bool.and_eq_true] using (List.all_eq_true.mp ok p hp)

private theorem actual_perm {a : Alignment} {x y : Rows} (h : Aligned x y a) :
    a.actual.Perm y.values := by
  rw [Alignment.actual, ← Rows.entries_values h.valid.candidate.rectangular]
  exact h.right_perm.map _

private theorem total_perm {xs ys : List Cell} (h : xs.Perm ys) :
    total xs = total ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [total] at ih ⊢; exact ih
  | swap => simp [total, Nat.add_left_comm]
  | trans _ _ ab bc => exact ab.trans bc

private theorem changed_sublist (ps : List Pair) :
    ((ps.filterMap event).map Witness.row).Sublist (ps.map fun p => p.1.2) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.filterMap_cons, List.map_cons]
    cases e : event p with
    | none => exact ih.cons _
    | some d =>
      obtain ⟨_, rfl⟩ := event_some.mp e
      exact ih.cons_cons _

private theorem strict {x y : Rows} {a : Alignment} (h : Aligned x y a) :
    ((summarize a).changes.map Witness.row).Pairwise (· < ·) := by
  apply List.Pairwise.sublist (changed_sublist a.pairs)
  have eq : a.pairs.map (fun p => p.1.2) = List.range' 0 x.entries.length := by
    simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.snd) h.source
  rw [eq]
  exact List.pairwise_lt_range' 1

private theorem membership {x y : Rows} {a : Alignment} (h : Aligned x y a)
    (ok : admissible a) (i : Nat) :
    i ∈ (summarize a).changes.map Witness.row ↔ i ∈ a.verdict.changed := by
  rw [summarize, List.mem_map]
  constructor
  · rintro ⟨d, member, rfl⟩
    obtain ⟨p, hp, eventAt⟩ := List.mem_filterMap.mp member
    obtain ⟨ne, rfl⟩ := event_some.mp eventAt
    obtain ⟨j, atRow⟩ := List.mem_iff_getElem?.mp hp
    obtain ⟨pos, _, _, _, flag⟩ := h.pair_at atRow
    rw [describe]
    dsimp only
    rw [pos, flag]
    exact fun same => ne (congrArg values same)
  · intro member
    cases lookup : a.pairs[i]? with
    | none =>
      rw [a.changed_eq, mem_mismatchRows] at member
      simp [Alignment.expected, Alignment.actual, Alignment.left, Alignment.right,
        List.getElem?_map, lookup] at member
    | some p =>
      obtain ⟨pos, _, _, _, flag⟩ := h.pair_at lookup
      have hp := List.mem_iff_getElem?.mpr ⟨i, lookup⟩
      obtain ⟨left, right⟩ := pair_valid ok hp
      refine ⟨describe p (values p.1.1.2) (values p.2.1.2), ?_, pos⟩
      apply List.mem_filterMap.mpr
      refine ⟨p, hp, event_some.mpr ⟨?_, rfl⟩⟩
      intro same
      exact flag.mp member (((valid_iff _).mp left).1.trans
        ((congrArg encode same).trans ((valid_iff _).mp right).1.symm))

namespace Certified

variable {x y : Rows} {v : Verdict} {r : Report}

theorem columns (h : Certified x y v r) :
    (∀ c ∈ x.values, valid c) ∧ (∀ c ∈ y.values, valid c) := by
  obtain ⟨a, aligned, ok, _, _⟩ := h
  constructor
  · rw [← aligned.expected_eq]
    intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (pair_valid ok hq).1
  · intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ((actual_perm aligned).mem_iff.mpr hc)
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (pair_valid ok hq).2

theorem totals (h : Certified x y v r) :
    r.expectedCount = total x.values ∧ r.actualCount = total y.values := by
  obtain ⟨a, aligned, _, _, rfl⟩ := h
  exact ⟨congrArg total aligned.expected_eq, total_perm (actual_perm aligned)⟩

/-- Every changed request has exactly one first-token witness, in the
    original source order, irrespective of physical partition order. -/
theorem rows (h : Certified x y v r) :
    r.changes.map Witness.row = v.changed := by
  obtain ⟨a, aligned, ok, rfl, rfl⟩ := h
  have l := strict aligned
  have u : a.verdict.changed.Pairwise (· < ·) := by
    rw [a.changed_eq]
    exact mismatchRows_strict _ _
  have nodup := fun (xs : List Nat) (order : xs.Pairwise (· < ·)) =>
    List.nodup_iff_pairwise_ne.mpr (order.imp (fun lt => Nat.ne_of_lt lt))
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ lt gt => (Nat.lt_asymm lt gt).elim)
    l u ((List.perm_ext_iff_of_nodup (nodup _ l) (nodup _ u)).mpr (membership aligned ok))

theorem witness (h : Certified x y v r) {d : Witness} (member : d ∈ r.changes) :
    Sound x y d := by
  obtain ⟨a, aligned, ok, _, rfl⟩ := h
  obtain ⟨p, hp, e⟩ := List.mem_filterMap.mp member
  obtain ⟨ne, rfl⟩ := event_some.mp e
  obtain ⟨left, right⟩ := pair_valid ok hp
  obtain ⟨xcell, lx⟩ := (valid_iff _).mp left
  obtain ⟨ycell, ly⟩ := (valid_iff _).mp right
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨pos, e1, e2, ids, _⟩ := aligned.pair_at hi
  refine ⟨values p.1.1.2, values p.2.1.2, ?_, ?_, lx, ly, describe_first p ne⟩
  · change x.entries[p.1.2]? = some (key p.1, _)
    rw [pos, e1, ← xcell]
    rfl
  · change y.entries[p.2.2]? = some (key p.1, _)
    rw [ids, e2, ← ycell]
    rfl

theorem counts (h : Certified x y v r) :
    r.count .substitution + r.count .earlyStop + r.count .extraSuffix = v.changed.length := by
  rw [r.partition, ← h.rows, List.length_map]

theorem keyed (h : Certified x y v r) : Keyed.Certified x y v := by
  obtain ⟨a, aligned, _, verdict, _⟩ := h
  exact ⟨a, aligned, verdict⟩

/-- The first reported request has a sound token witness and every earlier
    request has the identical ID and sequence somewhere in the candidate. -/
theorem first (h : Certified x y v r) {d : Witness} (hd : r.changes.head? = some d) :
    Sound x y d ∧ ∀ i < d.row, ∀ p, x.entries[i]? = some p → p ∈ y.entries := by
  refine ⟨h.witness (List.mem_of_mem_head? hd), ?_⟩
  have head : v.changed.head? = some d.row := by rw [← h.rows, List.head?_map, hd]; rfl
  have sorted := h.keyed.strictly_ordered
  intro i hi p hp
  apply Classical.byContradiction
  intro missing
  have mem := (h.keyed.positions i).mpr ⟨p, hp, missing⟩
  cases e : v.changed with
  | nil => simp [e] at head
  | cons j rest =>
    simp only [e, List.head?_cons, Option.some.injEq] at head
    rw [e, List.pairwise_cons] at sorted
    rw [e, List.mem_cons] at mem
    rcases mem with rfl | mem
    · omega
    have := sorted.1 i mem
    omega

theorem decision (h : Certified x y v r) :
    r.changes = [] ↔ x.entries.Perm y.entries := by
  rw [← h.keyed.decision, ← h.rows]
  simp

theorem bounded (h : Certified x y v r) (n : Nat) :
    r.changes.length = v.changed.length ∧
    (r.changes.take n).map Witness.row = v.changed.take n ∧
    r.changes.head?.map Witness.row = v.changed.head? := by
  rw [← h.rows]
  simp [List.map_take]

end Certified

/-- The logical check accepts exactly one-to-one ID tables with no null
    requests and only valid nonnegative int32 tokens. The CLI additionally
    checks the declared physical profile, including on empty descriptors. -/
theorem check_iff (x y : Table) :
    (∃ result, check x y = some result) ↔
    Compatible x.logical y.logical ∧
      (∀ c ∈ x.logical.values, valid c) ∧ (∀ c ∈ y.logical.values, valid c) := by
  constructor
  · rintro ⟨⟨v, r⟩, h⟩
    exact ⟨(Table.certified (checked h)).compatible, (certified h).columns⟩
  · rintro ⟨keys, left, right⟩
    obtain ⟨a, ok⟩ := (Table.align_iff x y).mpr keys
    have aligned := Table.align_sound ok
    have good : admissible a := by
      rw [admissible, List.all_eq_true]
      intro p hp
      rw [Bool.and_eq_true]
      constructor
      · apply left
        rw [← aligned.expected_eq]
        exact List.mem_map_of_mem (f := Prod.snd)
          (List.mem_map_of_mem (f := fun q : Pair => q.1.1) hp)
      · apply right
        apply (actual_perm aligned).mem_iff.mp
        exact List.mem_map_of_mem (f := Prod.snd)
          (List.mem_map_of_mem (f := fun q : Pair => q.2.1) hp)
    refine ⟨(a.verdict, summarize a), ?_⟩
    unfold Table.align at ok
    simp [check, assess, ok, finish, good]

/-- Kernel evaluator with the same verified merge sorts as the ID checker. -/
def replayRows (x y : Rows) : Option Result :=
  let xs := Replay.sortKeys x
  let ys := Replay.sortKeys y
  match Keyed.diagnose x y xs ys with
  | some _ => none
  | none =>
    let pairs := KernelSort.adaptive (xs.zip ys) (fun p q => decide (p.1.2 ≤ q.1.2))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => Nat.le_trans)
    finish ⟨pairs⟩

theorem replayRows_eq (x y : Rows) : replayRows x y = assess x y := by
  simp only [replayRows, Replay.sortKeys, KernelSort.adaptive_eq, assess, Keyed.align,
    Keyed.restore, Keyed.Rows.sorted]
  split <;> rename_i h <;> rw [h] <;> rfl

def replay (x y : Table) : Option Result :=
  replayRows ⟨Replay.cells x.ids, Replay.cells x.values⟩
    ⟨Replay.cells y.ids, Replay.cells y.values⟩

theorem replay_eq (x y : Table) : replay x y = check x y := by
  simp only [replay, check, Replay.cells_eq, Table.decode, replayRows_eq]

end Arrow.Tokens

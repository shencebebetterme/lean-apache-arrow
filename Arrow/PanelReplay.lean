import Arrow.Migration

/-! Replay a normalized cross-model decision matrix. The certificate checks
    every transition, both kinds of unanimity and the joint counts. It
    deliberately has no Parquet reader or model runtime in its hypotheses. -/

namespace Arrow.Panel.Replay

structure Decision where
  baseline : Nat
  candidate : Nat
  claimed : Event

structure Question where
  id : Nat
  choices : Nat
  gold : Nat
  decisions : List Decision
  claim : Outcome

/-- These rows are already aligned. Only the labels and key are used. -/
def Question.vote (q : Question) (v : Decision) : Vote :=
  ⟨q.id, .integer q.gold, .integer v.baseline, .integer v.candidate, 0, 0⟩

def Question.Valid (n : Nat) (q : Question) : Prop :=
  q.decisions.length = n ∧ 3 ≤ q.choices ∧ q.choices ≤ 5 ∧ q.gold < q.choices ∧
  q.claim = outcome (q.decisions.map q.vote) ∧
  ∀ v ∈ q.decisions, v.baseline < q.choices ∧ v.candidate < q.choices ∧
    describes (q.vote v) v.claimed

def Question.check (n : Nat) (q : Question) : Bool :=
  decide (q.decisions.length = n) && decide (3 ≤ q.choices) && decide (q.choices ≤ 5) &&
    decide (q.gold < q.choices) && decide (q.claim = outcome (q.decisions.map q.vote)) &&
    q.decisions.all fun v =>
      decide (v.baseline < q.choices) && decide (v.candidate < q.choices) &&
      decide ((q.vote v).event = v.claimed)

theorem Question.check_iff (n : Nat) (q : Question) : q.check n ↔ q.Valid n := by
  simp [check, Valid, event_iff, List.all_eq_true, and_assoc]

structure Counts where
  stable : Nat
  mixedRows : Nat
  allChanged : Nat
  oppositeRows : Nat
  sameChoice : Nat
  newChoice : Nat
  split : Nat
  converged : Nat
  neither : Nat
  deriving DecidableEq, Repr

def Counts.empty : Counts := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def Counts.add (a b : Counts) : Counts :=
  ⟨a.stable + b.stable, a.mixedRows + b.mixedRows, a.allChanged + b.allChanged,
   a.oppositeRows + b.oppositeRows, a.sameChoice + b.sameChoice, a.newChoice + b.newChoice,
   a.split + b.split, a.converged + b.converged, a.neither + b.neither⟩

private theorem Counts.assoc (x y z : Counts) : (x.add y).add z = x.add (y.add z) := by
  simp [add, Nat.add_assoc]

def Question.counts (q : Question) : Counts :=
  let f := outcome (q.decisions.map q.vote)
  ⟨(f.changed == 0).toNat, f.mixed.toNat, (f.changed == q.decisions.length).toNat,
    f.opposite.toNat, (decide (f.agreement = .sameChoice)).toNat,
    (decide (f.agreement = .newChoice)).toNat, (decide (f.agreement = .split)).toNat,
    (decide (f.agreement = .converged)).toNat, (decide (f.agreement = .neither)).toNat⟩

def aggregate : List Question → Counts
  | [] => .empty
  | q :: qs => q.counts.add (aggregate qs)

theorem aggregate_append (xs ys : List Question) :
    aggregate (xs ++ ys) = (aggregate xs).add (aggregate ys) := by
  induction xs with
  | nil => simp [aggregate, Counts.add, Counts.empty]
  | cons x xs ih => simp [aggregate, ih, Counts.assoc]

/-- The lower bound flows from one block to the next and prevents repeated
    sample IDs at a block boundary. Gaps are allowed for subsets. -/
def next : Nat → List Question → Option Nat
  | lo, [] => some lo
  | lo, q :: qs => if lo ≤ q.id then next (q.id + 1) qs else none

theorem next_ordered {lo hi : Nat} {xs : List Question} (h : next lo xs = some hi) :
    (xs.map Question.id).Pairwise (· < ·) ∧ ∀ q ∈ xs, lo ≤ q.id := by
  induction xs generalizing lo with
  | nil => simp
  | cons q qs ih =>
    rw [next] at h
    split at h
    · rename_i le
      obtain ⟨sorted, bound⟩ := ih h
      simp only [List.map_cons, List.pairwise_cons, List.forall_mem_map, List.forall_mem_cons]
      exact ⟨⟨fun v hv => bound v hv, sorted⟩, le,
        fun v hv => Nat.le_trans le (Nat.le_of_lt (bound v hv))⟩
    · contradiction

private theorem next_append {lo mid hi : Nat} {xs ys : List Question}
    (x : next lo xs = some mid) (y : next mid ys = some hi) :
    next lo (xs ++ ys) = some hi := by
  induction xs generalizing lo with
  | nil => cases Option.some.inj x; exact y
  | cons q qs ih =>
    rw [next] at x
    rw [List.cons_append, next]
    split at x <;> rename_i h <;> simp only [h, ite_true, ite_false]
    · exact ih x
    · contradiction

structure Block where
  rows : List Question
  summary : Counts

def Block.concat (a b : Block) : Block :=
  ⟨a.rows ++ b.rows, a.summary.add b.summary⟩

def check (models lo hi size : Nat) (b : Block) : Bool :=
  decide (next lo b.rows = some hi) && decide (b.rows.length = size) &&
  b.rows.all (Question.check models) && decide (aggregate b.rows = b.summary)

structure Verified (models lo hi size : Nat) (b : Block) : Prop where
  order : next lo b.rows = some hi
  length : b.rows.length = size
  transitions : ∀ q ∈ b.rows, q.Valid models
  totals : aggregate b.rows = b.summary

theorem checked {n lo hi size : Nat} {b : Block} (h : check n lo hi size b) :
    Verified n lo hi size b := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Question.check_iff] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem Verified.concat {n lo mid hi left right : Nat} {a b : Block}
    (x : Verified n lo mid left a) (y : Verified n mid hi right b) :
    Verified n lo hi (left + right) (a.concat b) := by
  exact ⟨next_append x.order y.order,
    by simp [Block.concat, x.length, y.length],
    List.forall_mem_append.mpr ⟨x.transitions, y.transitions⟩,
    by simp [Block.concat, aggregate_append, x.totals, y.totals]⟩

end Arrow.Panel.Replay

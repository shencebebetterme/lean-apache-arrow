import Arrow.BatchMembers

/-! Compare the entire batch of each unique sample ID after alignment.
    Requests may move, and the two systems may name their groups differently.
    Any split or merge identifies the actual ID of a lost or gained peer. -/

namespace Arrow.Batches

open Keyed

structure Witness where
  row : Nat
  candidateRow : Nat
  id : Int
  expectedBatch : Int
  actualBatch : Int
  expectedSize : Nat
  actualSize : Nat
  missing : Option Int
  added : Option Int
  deriving Repr, DecidableEq

def Witness.changed (d : Witness) : Bool := d.missing.isSome || d.added.isSome

def inspect (left right : Index.Cache) (p : Pair) : Witness :=
  let s := left[before p]?
  let t := right[after p]?
  ⟨p.1.2, p.2.2, sample p, before p, after p, Index.size s, Index.size t,
    (Index.firstOther after p s).map sample, (Index.firstOther before p t).map sample⟩

def observe (ps : List Pair) : Pair → Witness :=
  inspect (Index.build before after ps) (Index.build after before ps)

/-- Bind both indexes before mapping. A partially applied `observe`
    can cause native code to rebuild them for each request. -/
def changes (a : Alignment) : List Witness :=
  let left := Index.build before after a.pairs
  let right := Index.build after before a.pairs
  (a.pairs.map (inspect left right)).filter Witness.changed

theorem changes_eq (a : Alignment) :
    changes a = (a.pairs.map (observe a.pairs)).filter Witness.changed := rfl

def finish (a : Alignment) : Option (List Witness) :=
  if admissible a then some (changes a) else none

def assess (x y : Rows) : Option (List Witness) :=
  match align x y with
  | .error _ => none
  | .ok a => finish a

def check (x y : Table) := assess x.decode y.decode

def Certified (x y : Rows) (r : List Witness) : Prop :=
  ∃ a, Aligned x y a ∧ admissible a ∧ changes a = r

theorem certified {x y : Table} {r : List Witness}
    (ok : check x y = some r) : Certified x.logical y.logical r := by
  unfold check assess at ok
  cases found : align x.decode y.decode with
  | error _ => simp [found] at ok
  | ok a =>
    rw [found] at ok
    change finish a = some r at ok
    unfold finish at ok
    split at ok
    · rename_i good
      exact ⟨a, Table.align_sound found, good, Option.some.inj ok⟩
    · contradiction

structure Facts (x y : Rows) (d : Witness) : Prop where
  source : x.entries[d.row]? = some (d.id, Cell.integer d.expectedBatch)
  target : y.entries[d.candidateRow]? = some (d.id, Cell.integer d.actualBatch)
  leftSize : d.expectedSize = Size x d.expectedBatch
  rightSize : d.actualSize = Size y d.actualBatch
  lost : Inclusion x y d.expectedBatch d.actualBatch d.missing
  gained : Inclusion y x d.actualBatch d.expectedBatch d.added

/-- A reference row whose ID occurs in two batches with different members. -/
def ChangedAt (x y : Rows) (i : Nat) : Prop :=
  ∃ (id s t : Int) (j : Nat), x.entries[i]? = some (id, Cell.integer s) ∧
    y.entries[j]? = some (id, Cell.integer t) ∧ ¬ SameMembers x y s t

theorem Facts.changed_iff {x y : Rows} {d : Witness} (h : Facts x y d) :
    d.changed = true ↔ ¬ SameMembers x y d.expectedBatch d.actualBatch := by
  have both : d.missing = none ∧ d.added = none ↔
      SameMembers x y d.expectedBatch d.actualBatch := by
    rw [h.lost.complete, h.gained.complete]
    exact ⟨fun ⟨l, r⟩ id => ⟨l id, r id⟩, fun same => ⟨fun i => (same i).mp, fun i => (same i).mpr⟩⟩
  rw [← both]
  cases m : d.missing <;> cases a : d.added <;> simp [Witness.changed, m, a]

private theorem facts {x y : Rows} {a : Alignment} (h : Aligned x y a) (ok : admissible a)
    {p : Pair} (hp : p ∈ a.pairs) : Facts x y (observe a.pairs p) := by
  have prep := prepare h ok
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨pos, src, dst, _, _⟩ := h.pair_at hi
  obtain ⟨l, r⟩ := pair_labels h ok hp
  refine ⟨?_, ?_, prep.size (before p), prep.swap.size (after p),
    prep.inclusion p, prep.swap.inclusion p⟩
  · change x.entries[p.1.2]? = some (sample p, Cell.integer (before p))
    rw [pos, src, l]
  · change y.entries[p.2.2]? = some (sample p, Cell.integer (after p))
    rw [dst, r]

theorem unique {x : Rows} (h : x.Valid) {id : Int} {a b : Cell}
    (ha : (id, a) ∈ x.entries) (hb : (id, b) ∈ x.entries) : a = b := by
  have nd : (x.entries.map Prod.fst).Nodup := by
    rw [Rows.entries_keys h.rectangular]
    exact h.unique
  exact (Prod.mk.inj (unique_entry nd ha hb rfl)).2

theorem Facts.distinct {x y : Rows} {d : Witness} (h : Facts x y d) :
    d.missing ≠ some d.id ∧ d.added ≠ some d.id := by
  exact ⟨fun lost => (h.lost.witness _ lost).2 (List.mem_iff_getElem?.mpr ⟨_, h.target⟩),
    fun gained => (h.gained.witness _ gained).2 (List.mem_iff_getElem?.mpr ⟨_, h.source⟩)⟩

/-- Two sample IDs ran in one execution call. Its numeric label is immaterial. -/
def Together (x : Rows) (i j : Int) : Prop :=
  ∃ s, Member x s i ∧ Member x s j

theorem together_iff {x : Rows} (valid : x.Valid) {i s : Int} (m : Member x s i) (j : Int) :
    Together x i j ↔ Member x s j := by
  constructor
  · rintro ⟨t, first, second⟩
    rwa [← Cell.integer.inj (unique valid first m)]
  · exact fun second => ⟨s, m, second⟩

private theorem partner {x y : Rows} {ps : List Pair} {f g : Index.Label}
    (h : Prepared x y ps f g) {i s : Int} (m : Member x s i) : ∃ t, Member y t i := by
  obtain ⟨p, hp, eq⟩ := List.mem_map.mp (h.left.mem_iff.mpr m)
  exact ⟨g p, h.right.mem_iff.mp (List.mem_map.mpr ⟨p, hp, by rw [(Prod.mk.inj eq).1]⟩)⟩

namespace Certified

variable {x y : Rows} {r : List Witness}

theorem compatible (h : Certified x y r) : Compatible x y := by
  obtain ⟨_, aligned, _, _⟩ := h
  exact aligned.valid

theorem witness (h : Certified x y r) {d : Witness} (mem : d ∈ r) :
    Facts x y d ∧ ¬ SameMembers x y d.expectedBatch d.actualBatch := by
  obtain ⟨a, aligned, ok, rfl⟩ := h
  rw [changes_eq] at mem
  obtain ⟨mem, changed⟩ := List.mem_filter.mp mem
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
  have result := facts aligned ok hp
  exact ⟨result, result.changed_iff.mp changed⟩

/-- Each changed request appears once, in original reference order. -/
theorem strict (h : Certified x y r) : (r.map Witness.row).Pairwise (· < ·) := by
  obtain ⟨a, aligned, _, rfl⟩ := h
  rw [changes_eq]
  refine List.Pairwise.sublist (List.filter_sublist.map Witness.row) ?_
  have pos : (a.pairs.map Prod.fst).map Prod.snd = List.range' 0 x.entries.length := by
    rw [aligned.source, List.zipIdx_map_snd]
  rw [List.map_map] at pos ⊢
  change (a.pairs.map (Prod.snd ∘ Prod.fst)).Pairwise (· < ·)
  rw [pos]
  exact List.pairwise_lt_range' 1

/-- Completeness uses the original entries. Equal cardinalities alone
    cannot establish equal batch membership. -/
theorem rows (h : Certified x y r) (i : Nat) :
    i ∈ r.map Witness.row ↔ ChangedAt x y i := by
  constructor
  · intro mem
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp mem
    obtain ⟨result, bad⟩ := h.witness hd
    exact ⟨d.id, d.expectedBatch, d.actualBatch, d.candidateRow, result.source, result.target, bad⟩
  · rintro ⟨id, s, t, j, src, dst, different⟩
    obtain ⟨a, aligned, ok, rfl⟩ := h
    have member : ((id, Cell.integer s), i) ∈ x.entries.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr src
    rw [← aligned.source] at member
    obtain ⟨p, hp, pos⟩ := List.mem_map.mp member
    obtain ⟨label, row⟩ := Prod.mk.inj pos
    have result := facts aligned ok hp
    have left := (pair_labels aligned ok hp).1.trans label
    have sampleId := (Prod.mk.inj left).1
    have groupId := Cell.integer.inj (Prod.mk.inj left).2
    have right := List.mem_iff_getElem?.mpr ⟨p.2.2, show y.entries[p.2.2]? =
        some (sample p, Cell.integer (after p)) from result.target⟩
    rw [sampleId] at right
    have target := Cell.integer.inj (unique aligned.valid.candidate right
      (List.mem_iff_getElem?.mpr ⟨j, dst⟩))
    rw [changes_eq]
    refine List.mem_map.mpr ⟨observe a.pairs p, List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨p, hp, rfl⟩, result.changed_iff.mpr ?_⟩, row⟩
    change ¬ SameMembers x y (before p) (after p)
    rwa [groupId, target]

theorem decision (h : Certified x y r) :
    r = [] ↔ ∀ i, ¬ ChangedAt x y i := by
  simp only [← h.rows]
  cases r with
  | nil => simp
  | cons d ds =>
    exact ⟨by simp, fun none => (none d.row (by simp)).elim⟩

/-- The empty report characterizes equality of the pairwise co-batching
    relations across the whole ID space. Labels and physical order can differ. -/
theorem together (h : Certified x y r) :
    r = [] ↔ ∀ i j, Together x i j ↔ Together y i j := by
  have valid := h.compatible
  rw [h.decision]
  constructor
  · intro clear i j
    have same {s t : Int} (left : Member x s i) (right : Member y t i) : SameMembers x y s t := by
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp left
      obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp right
      exact Classical.byContradiction fun bad => clear k ⟨i, s, t, l, hk, hl, bad⟩
    obtain ⟨_, aligned, ok, _⟩ := h
    have prep := prepare aligned ok
    constructor
    · rintro ⟨s, a, b⟩
      obtain ⟨t, c⟩ := partner prep a
      exact ⟨t, c, (same a c j).mp b⟩
    · rintro ⟨t, a, b⟩
      obtain ⟨s, c⟩ := partner prep.swap a
      exact ⟨s, c, (same c a j).mpr b⟩
  · rintro same k ⟨i, s, t, l, hk, hl, bad⟩
    apply bad
    intro j
    have left : Member x s i := List.mem_iff_getElem?.mpr ⟨k, hk⟩
    have right : Member y t i := List.mem_iff_getElem?.mpr ⟨l, hl⟩
    rw [← together_iff valid.expected left, ← together_iff valid.candidate right, same]

end Certified

end Arrow.Batches

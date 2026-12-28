import Arrow.Keyed

/-! Join independently ordered pairs of prediction tables to a shared answer
    key. Columns are models, rows are questions. A record retains the original
    positions at which a model made its two predictions. -/

namespace Arrow.Panel

open Keyed

structure Track where
  baseline : Table
  candidate : Table

structure Vote where
  id : Int
  gold : Cell
  baseline : Cell
  candidate : Cell
  baselineRow : Nat
  candidateRow : Nat
  deriving Repr

abbrev Matrix := List (List Vote)

def merge (a b : Pair) : Vote :=
  ⟨key a.1, a.1.1.2, a.2.1.2, b.2.1.2, a.2.2, b.2.2⟩

def column (a b : Alignment) : List Vote :=
  (a.pairs.zip b.pairs).map (fun p => merge p.1 p.2)

def prepend (c : List Vote) (m : Matrix) : Matrix :=
  (c.zip m).map (fun p => p.1 :: p.2)

/-- Each model uses its own two permutations, both relative to the same
    master. A failed alignment aborts the entire panel. -/
def join (gold : Table) : List Track → Option Matrix
  | [] => some (List.replicate gold.decode.entries.length [])
  | t :: ts =>
    match gold.align t.baseline, gold.align t.candidate, join gold ts with
    | .ok a, .ok b, some m => some (prepend (column a b) m)
    | _, _, _ => none

structure Exact (gold : Table) (ts : List Track) (m : Matrix) : Prop where
  height : m.length = gold.logical.entries.length
  width : ∀ row ∈ m, row.length = ts.length
  columns : ∀ {j : Nat} {t : Track}, ts[j]? = some t →
    ∃ a b, Aligned gold.logical t.baseline.logical a ∧
      Aligned gold.logical t.candidate.logical b ∧
      m.map (fun row => row[j]?) = (column a b).map some

private theorem size {x y : Rows} {a : Alignment} (h : Aligned x y a) :
    a.pairs.length = x.entries.length := by
  simpa using congrArg List.length h.source

private theorem column_length {x y z : Rows} {a b : Alignment}
    (l : Aligned x y a) (r : Aligned x z b) : (column a b).length = x.entries.length := by
  simp [column, size l, size r]

private theorem head (c : List Vote) (m : Matrix) (len : c.length = m.length) :
    (prepend c m).map (fun row => row[0]?) = c.map some := by
  rw [prepend, List.map_map]
  change (c.zip m).map (some ∘ Prod.fst) = _
  rw [← List.map_map, List.map_fst_zip (Nat.le_of_eq len)]

private theorem tail (c : List Vote) (m : Matrix) (len : c.length = m.length) (j : Nat) :
    (prepend c m).map (fun row => row[j + 1]?) = m.map (fun row => row[j]?) := by
  rw [prepend, List.map_map]
  change (c.zip m).map ((fun row : List Vote => row[j]?) ∘ Prod.snd) = _
  rw [← List.map_map, List.map_snd_zip (Nat.le_of_eq len.symm)]

theorem exact_join {g : Table} {ts : List Track} {m : Matrix} (ok : join g ts = some m) :
    Exact g ts m := by
  induction ts generalizing m with
  | nil =>
    simp only [join, Table.decode_eq, Option.some.injEq] at ok
    subst m
    refine ⟨by simp, ?_, by simp⟩
    intro row mem
    rw [(List.mem_replicate.mp mem).2]
    rfl
  | cons t ts ih =>
    rw [join] at ok
    split at ok
    · rename_i a b rest ha hb next
      obtain rfl := Option.some.inj ok
      have left := Table.align_sound ha
      have right := Table.align_sound hb
      have old := ih next
      have len := (column_length left right).trans old.height.symm
      refine ⟨by simp [prepend, len, old.height], ?_, ?_⟩
      · intro row mem
        obtain ⟨⟨v, r⟩, hr, rfl⟩ := List.mem_map.mp mem
        have belongs := (List.of_mem_zip hr).2
        simp [old.width _ belongs]
      · intro j track found
        cases j with
        | zero =>
          have eq : t = track := Option.some.inj found
          subst track
          exact ⟨a, b, left, right, head _ _ len⟩
        | succ j =>
          obtain ⟨x, y, valid, paired, order⟩ := old.columns (j := j) found
          exact ⟨x, y, valid, paired, (tail _ _ len j).trans order⟩
    · contradiction

namespace Exact

variable {g : Table} {ts : List Track} {m : Matrix} {t : Track} {j : Nat}

/-- Given a logical question and model, recover all three original rows
    for the same key, even when the two workers wrote in different orders. -/
theorem lookup (h : Exact g ts m) (track : ts[j]? = some t)
    {i : Nat} {row : List Vote} {v : Vote}
    (line : m[i]? = some row) (cell : row[j]? = some v) :
    g.logical.entries[i]? = some (v.id, v.gold) ∧
    t.baseline.logical.entries[v.baselineRow]? = some (v.id, v.baseline) ∧
    t.candidate.logical.entries[v.candidateRow]? = some (v.id, v.candidate) := by
  obtain ⟨a, b, left, right, order⟩ := h.columns track
  have atRow := congrArg (fun cols => cols[i]?) order
  simp only [List.getElem?_map, line, Option.map_some, cell, column, List.zip_eq_zipWith, List.getElem?_zipWith] at atRow
  cases ea : a.pairs[i]? with
  | none => simp [ea] at atRow
  | some p =>
    cases eb : b.pairs[i]? with
    | none => simp [eb] at atRow
    | some q =>
      simp [ea, eb] at atRow
      subst v
      obtain ⟨_, master, src, keyA, _⟩ := left.pair_at ea
      obtain ⟨_, same, dst, keyB, _⟩ := right.pair_at eb
      have id : key p.1 = key q.1 := congrArg Prod.fst (Option.some.inj (master.symm.trans same))
      refine ⟨master, ?_, ?_⟩
      · change t.baseline.logical.entries[p.2.2]? = some (key p.1, p.2.1.2)
        rw [src, keyA]
        rfl
      · change t.candidate.logical.entries[q.2.2]? = some (key p.1, q.2.1.2)
        rw [dst, id, keyB]
        rfl

/-- Every physical row in each of the two files is consumed exactly once.
    The option layer makes a missing model slot different from row zero. -/
theorem permutations (h : Exact g ts m) (track : ts[j]? = some t) :
    (m.map fun row => row[j]?.map Vote.baselineRow).Perm
      ((List.range t.baseline.logical.values.length).map some) ∧
    (m.map fun row => row[j]?.map Vote.candidateRow).Perm
      ((List.range t.candidate.logical.values.length).map some) := by
  obtain ⟨a, b, left, right, order⟩ := h.columns track
  have eq (f : Vote → Nat) :
      m.map (fun row => row[j]?.map f) = ((column a b).map f).map some := by
    have mapped := congrArg (List.map (Option.map f)) order
    simpa only [List.map_map, Function.comp_def, Option.map_some] using mapped
  rw [eq, eq]
  have len := (size left).trans (size right).symm
  have l : (column a b).map Vote.baselineRow = a.positions := by
    rw [column, List.map_map]
    change (a.pairs.zip b.pairs).map ((fun p : Pair => p.2.2) ∘ Prod.fst) = _
    rw [← List.map_map, List.map_fst_zip (Nat.le_of_eq len)]
    rfl
  have r : (column a b).map Vote.candidateRow = b.positions := by
    rw [column, List.map_map]
    change (a.pairs.zip b.pairs).map ((fun p : Pair => p.2.2) ∘ Prod.snd) = _
    rw [← List.map_map, List.map_snd_zip (Nat.le_of_eq len.symm)]
    rfl
  rw [l, r]
  exact ⟨left.permutation.map some, right.permutation.map some⟩

/-- All model votes in a question row recover one and the same answer key. -/
theorem master (h : Exact g ts m) {i : Nat} {row : List Vote} {v : Vote}
    (line : m[i]? = some row) (member : v ∈ row) :
    g.logical.entries[i]? = some (v.id, v.gold) := by
  obtain ⟨k, cell⟩ := List.mem_iff_getElem?.mp member
  have bound : k < ts.length := by
    rw [← h.width row (List.mem_iff_getElem?.mpr ⟨i, line⟩)]
    exact (List.getElem?_eq_some_iff.mp cell).choose
  exact (h.lookup (List.getElem?_eq_getElem bound) line cell).1

theorem common (h : Exact g ts m) {i : Nat} {row : List Vote} {v w : Vote}
    (line : m[i]? = some row) (left : v ∈ row) (right : w ∈ row) :
    v.id = w.id ∧ v.gold = w.gold :=
  Prod.mk.inj (Option.some.inj ((h.master line left).symm.trans (h.master line right)))

end Exact

theorem join_iff (g : Table) (ts : List Track) :
    (∃ m, join g ts = some m) ↔
    ∀ t ∈ ts, Compatible g.logical t.baseline.logical ∧ Compatible g.logical t.candidate.logical := by
  constructor
  · rintro ⟨m, ok⟩ t mem
    obtain ⟨_, atModel⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨_, _, left, right, _⟩ := (exact_join ok).columns atModel
    exact ⟨left.valid, right.valid⟩
  · induction ts with
    | nil => exact fun _ => ⟨_, rfl⟩
    | cons t ts ih =>
      intro valid
      obtain ⟨l, r⟩ := valid t List.mem_cons_self
      obtain ⟨a, ha⟩ := (Table.align_iff ..).mpr l
      obtain ⟨b, hb⟩ := (Table.align_iff ..).mpr r
      obtain ⟨m, eq⟩ := ih fun v hv => valid v (List.mem_cons_of_mem _ hv)
      exact ⟨prepend (column a b) m, by rw [join, ha, hb, eq]⟩

end Arrow.Panel

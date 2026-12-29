import Arrow

/-!
Render a standalone proof about two validated physical snapshots.
No input strings or file names appear as syntax. All data become natural
number literals. The proof starts at these buffers, not the JSON parser.
-/

namespace Arrow.Certificate

private def bytes (b : ByteArray) : String :=
  "⟨#[" ++ String.intercalate ", " (b.data.toList.map toString) ++ "]⟩"

private def bitmap : Bitmap → String
  | none => "none"
  | some b => "(some " ++ bytes b ++ ")"

private def window (w : Window) : String := s!"⟨{w.offset}, {w.length}⟩"

private def segments (s : Segments) : String :=
  let width := match s.width with
    | .i32 => ".i32"
    | .i64 => ".i64"
  s!"⟨{bitmap s.validity}, {width}, {bytes s.offsets}⟩"

private def word (w : WordWidth) : String := s!".w{w.bytes * 8}"

private def column : Column → String
  | .boolean valid data => s!".boolean {bitmap valid} {bytes data}"
  | .integer valid w signed data =>
    s!".integer {bitmap valid} {word w} {signed} {bytes data}"
  | .binary s data => s!".binary {segments s} {bytes data}"
  | .list s w child => s!".list {segments s} {window w} ({column child})"
  | .dictionary k w values =>
    let keys := s!"⟨{bitmap k.validity}, {word k.width}, {bytes k.data}⟩"
    s!".dictionary {keys} {window w} ({column values})"

private def chunks (name : String) (cs : Chunked) : String :=
  let parts := cs.parts.zipIdx.map fun (c,i) =>
    let n := s!"{name}{i}"
    let v := c.view
    let literal := s!"def {n} : View :=\n  ⟨{column v.column}, {window v.window}⟩"
    let proof := s!"⟨{n}, (Column.validate_iff {n}.column {n}.window).mp (by decide +kernel)⟩"
    (literal, proof)
  let views := String.intercalate "\n\n" (parts.map Prod.fst)
  let checked := String.intercalate ",\n   " (parts.map Prod.snd)
  views ++ s!"\n\ndef {name} : Chunked :=\n  ⟨[{checked}]⟩"

/-- Emit equality for a match, or a proof of inequality and the *complete*
    set of different rows. Both include validity, null counts and slice semantics.
    Replay with Lean to check all computed claims independently. -/
def render (source : Chunked) (steps : Plan) (candidate : Chunked) : Bool × String :=
  let rows := source.changedRows steps candidate
  let selected := source.slice steps
  let plan := String.intercalate ", " (steps.map fun r => s!"⟨{r.start}, {r.count}⟩")
  let decision := if rows.isEmpty then
      "theorem decision : steps.logical source.logical = candidate.logical :=\n" ++
      "  (Chunked.changedRows_empty_iff source steps candidate).mp checked"
    else
      "theorem decision : steps.logical source.logical ≠ candidate.logical := by\n" ++
      "  intro same\n" ++
      "  have h := (Chunked.changedRows_empty_iff source steps candidate).mpr same\n" ++
      "  rw [checked] at h\n" ++
      "  contradiction"
  (rows.isEmpty, String.intercalate "\n" [
    "import Arrow", "",
    "-- Contains all underlying bytes, including masked values and unsliced data.",
    "open Arrow", "namespace ArrowCase", "",
    "set_option maxRecDepth 8192", "set_option maxHeartbeats 20000000", "",
    chunks "source" source, "", chunks "candidate" candidate, "",
    s!"def steps : Plan := [{plan}]", "",
    "theorem slice : (source.slice steps).storage = source.storage ∧",
    "    (source.slice steps).decode = steps.logical source.logical :=",
    "  ⟨source.same_storage steps, source.slice_correct steps⟩", "",
    s!"theorem statistics : (source.slice steps).length = {selected.length} ∧",
    s!"    (source.slice steps).encodedNullCount = {selected.encodedNullCount} ∧",
    s!"    (source.slice steps).nullCount = {selected.nullCount} ∧",
    s!"    candidate.length = {candidate.length} ∧",
    s!"    candidate.encodedNullCount = {candidate.encodedNullCount} ∧",
    s!"    candidate.nullCount = {candidate.nullCount} := by decide +kernel", "",
    s!"theorem checked : source.changedRows steps candidate = {rows} := by",
    "  rw [← Replay.indices_eq]",
    "  decide +kernel", "",
    "theorem positions (i : Nat) :",
    s!"    (steps.logical source.logical)[i]? ≠ candidate.logical[i]? ↔ i ∈ {rows} := by",
    "  rw [← checked, Chunked.changedRows_eq, mem_mismatchRows]", "",
    decision, "", "#print axioms positions", "#print axioms decision",
    "end ArrowCase"])

private def cell : Cell → String
  | .null => ".null"
  | .integer v => s!".integer ({v})"
  | .boolean v => s!".boolean {v}"
  | .binary data => s!".binary {data}"
  | .list values => ".list [" ++ String.intercalate ", " (values.map cell) ++ "]"

/-- Each checked Arrow chunk has a separate kernel proof linking its
    concrete buffer bytes to the list used by the global sort/merge. -/
private def blocks (name : String) (cs : Chunked) (tokenColumn : Bool := false) : String :=
  let parts := cs.parts.zipIdx.map fun (c, i) =>
    let n := s!"{name}{i}"
    let v := c.view
    let items := String.intercalate ", " (c.decode.map cell)
    let raw := s!"⟨{n}View, (Column.validate_iff {n}View.column {n}View.window).mp (by decide +kernel)⟩"
    let eq := "(Cell.equalList_iff _ _).mp (by decide +kernel)"
    let body := if tokenColumn then s!"  Tokens.block {raw}\n   [{items}] ({eq})"
      else s!"  ⟨{raw},\n   [{items}], {eq}⟩"
    let code := String.intercalate "\n" [
      s!"def {n}View : View :=\n  ⟨{column v.column}, {window v.window}⟩",
      s!"def {n} : Replay.Block :=", body]
    (code, n)
  let defs := String.intercalate "\n\n" (parts.map Prod.fst)
  let refs := String.intercalate ", " (parts.map Prod.snd)
  defs ++ s!"\n\ndef {name} : Chunked := Replay.physical [{refs}]"

private def inOrder : List Int → Bool
  | [] | [_] => true
  | i :: j :: rest => decide (i ≤ j) && inOrder (j :: rest)

/-- A reordered source requires both sorting by ID and sorting back by
    source position. Check each numeric sort in its own kernel declaration
    before reducing the final join and comparison. -/
private def checkpoint (name : String) (table : Keyed.Table) (rows : Keyed.Rows)
    (idSource : String := "") : String :=
  let ordered := rows.sorted.toArray
  let groups := (List.range ((ordered.size + 127) / 128)).map fun i =>
    let group := s!"{name}Rows{i}"
    let records := (ordered.extract (i*128) ((i+1)*128)).toList.map fun r =>
      s!"(({r.1.1}, {cell r.1.2}), {r.2})"
    let items := String.intercalate ", " records
    (s!"def {group} : List Located := [{items}]", group)
  let declarations := String.intercalate "\n" (groups.map Prod.fst)
  let names := String.intercalate ", " (groups.map Prod.snd)
  let reference := fun (part : String) (c : Chunked) =>
    let base := if part == "Ids" && !idSource.isEmpty then idSource else name
    let refs := (List.range c.parts.length).map fun i => s!"{base}{part}{i}"
    "Replay.logical [" ++ String.intercalate ", " refs ++ "]"
  let ids := reference "Ids" table.ids
  let values := reference "Values" table.values
  String.intercalate "\n" [
    declarations,
    s!"def {name}Sorted : List Located := [{names}].flatten",
    s!"theorem {name}Order : Replay.sortKeys ⟨{ids}, {values}⟩ = {name}Sorted :=",
    "  (Replay.equalLocations_iff _ _).mp (by decide +kernel)", ""]

private def optionalToken : Option Nat → String
  | some n => s!"some {n}"
  | none => "none"

private def witness (d : Tokens.Witness) : String :=
  s!"⟨{d.row}, {d.candidateRow}, ({d.id}), {d.index}, {d.expectedLength}, {d.actualLength}, " ++
    s!"{optionalToken d.expected}, {optionalToken d.actual}⟩"

private def tokenProof (r : Tokens.Report) (prepare : String) : String :=
  let notes := String.intercalate ", " (r.changes.map witness)
  String.intercalate "\n" [
    s!"def tokenReport : Tokens.Report := ⟨{r.expectedCount}, {r.actualCount}, [{notes}]⟩", "",
    "theorem tokenLayout : Tokens.profile source.values ∧ Tokens.profile candidate.values :=",
    "  by decide +kernel", "",
    "theorem tokenChecked : Tokens.check source candidate = some (verdict, tokenReport) := by",
    "  rw [← Tokens.replay_eq]",
    "  unfold Tokens.replay source candidate sourceIds sourceValues candidateIds candidateValues",
    "  simp only [Replay.cells_physical]",
    prepare ++ "  decide +kernel", "",
    "theorem tokenResult : Tokens.Certified source.logical candidate.logical verdict tokenReport :=",
    "  Tokens.certified tokenChecked", "",
    "theorem tokenColumns : (∀ c ∈ source.logical.values, Tokens.valid c) ∧",
    "    (∀ c ∈ candidate.logical.values, Tokens.valid c) := tokenResult.columns", "",
    "theorem tokenTotals : tokenReport.expectedCount = Tokens.total source.logical.values ∧",
    "    tokenReport.actualCount = Tokens.total candidate.logical.values ∧",
    s!"    tokenReport.count .substitution = {r.count .substitution} ∧",
    s!"    tokenReport.count .earlyStop = {r.count .earlyStop} ∧",
    s!"    tokenReport.count .extraSuffix = {r.count .extraSuffix} ∧",
    "    tokenReport.count .substitution + tokenReport.count .earlyStop +",
    "      tokenReport.count .extraSuffix = verdict.changed.length :=",
    "  ⟨tokenResult.totals.1, tokenResult.totals.2, by decide +kernel,",
    "   by decide +kernel, by decide +kernel, tokenResult.counts⟩", "",
    "theorem tokenRows : tokenReport.changes.map Tokens.Witness.row = verdict.changed :=",
    "  tokenResult.rows", "",
    "theorem tokenWitness (d : Tokens.Witness) (member : d ∈ tokenReport.changes) :",
    "    Tokens.Sound source.logical candidate.logical d := tokenResult.witness member", "",
    "theorem tokenDecision : tokenReport.changes = [] ↔",
    "    source.logical.entries.Perm candidate.logical.entries := tokenResult.decision", "",
    "#print axioms tokenWitness", "#print axioms tokenDecision", "",
    "theorem checked : source.check candidate = some verdict := Tokens.checked tokenChecked"]

/-- A keyed proof includes all four physical columns, integer ID validity,
    a one-to-one gather and a characterization of every lost ID/value pair. -/
def renderKeyed (source candidate : Keyed.Table) (a : Keyed.Alignment)
    (tokens : Option Tokens.Report := none) : Bool × String :=
  let v := a.verdict
  let rows := source.decode
  let evaluator := if tokens.isSome then "Tokens.replayRows" else "Replay.assessTake"
  let (extra, prepare) := if inOrder rows.keys then ("", "") else
    (checkpoint "source" source rows ++ checkpoint "candidate" candidate candidate.decode,
      s!"  rw [{evaluator}, sourceOrder, candidateOrder]\n")
  let proof := match tokens with
    | some r => tokenProof r prepare
    | none => String.intercalate "\n" [
        s!"def takeIndices : List Nat := {a.positions}", "",
        "theorem checkedTake : Replay.withTake source candidate = some (verdict, takeIndices) := by",
        "  unfold Replay.withTake source candidate sourceIds sourceValues candidateIds candidateValues",
        "  simp only [Replay.cells_physical]",
        prepare ++ "  decide +kernel", "",
        "theorem checked : source.check candidate = some verdict :=",
        "  (Replay.withTake_iff.mp checkedTake).1", "",
        "theorem uniqueTake (other : List Nat) :",
        "    gather other candidate.logical.ids = source.logical.ids.map some ↔ other = takeIndices :=",
        "  Replay.uniqueTake checkedTake other", "",
        "theorem takeRows : takeIndices.Perm (List.range candidate.logical.values.length) ∧",
        "    takeIndices.zipIdx.countP (fun p => p.1 != p.2) = verdict.movedCount ∧",
        "    ∀ i, i ∈ verdict.changed ↔ (source.logical.values.map some)[i]? ≠",
        "      (gather takeIndices candidate.logical.values)[i]? :=",
        "  (Table.certified checked).take (Replay.withTake_iff.mp checkedTake).2"]
  let decision := if v.changed.isEmpty then
      "theorem decision : source.logical.entries.Perm candidate.logical.entries :=\n" ++
      "  result.decision.mp (by rfl)"
    else
      "theorem decision : ¬source.logical.entries.Perm candidate.logical.entries := by\n" ++
      "  intro same\n" ++
      "  have impossible := result.decision.mpr same\n" ++
      "  cases impossible"
  (v.changed.isEmpty, String.intercalate "\n" [
    "import Arrow", "",
    "-- Full physical snapshots. Keep IDs, predictions and hidden bytes private.",
    "open Arrow Arrow.Keyed", "namespace ArrowKeyedCase", "",
    "set_option maxRecDepth 65536", "set_option maxHeartbeats 50000000", "",
    blocks "sourceIds" source.ids, "", blocks "sourceValues" source.values tokens.isSome, "",
    blocks "candidateIds" candidate.ids, "", blocks "candidateValues" candidate.values tokens.isSome, "",
    "def source : Table := ⟨sourceIds, sourceValues⟩",
    "def candidate : Table := ⟨candidateIds, candidateValues⟩",
    s!"def verdict : Verdict := ⟨{v.movedCount}, {v.changed}⟩", "",
    s!"theorem statistics : source.ids.length = {source.ids.length} ∧",
    s!"    source.values.length = {source.values.length} ∧",
    s!"    candidate.ids.length = {candidate.ids.length} ∧",
    s!"    candidate.values.length = {candidate.values.length} := by decide +kernel", "",
    extra ++ proof, "",
    "theorem result : Certified source.logical candidate.logical verdict :=",
    "  Table.certified checked", "",
    "theorem keys : Compatible source.logical candidate.logical := result.compatible", "",
    "theorem alignment :",
    "    ∃ indices : List Nat, indices.Perm (List.range candidate.logical.values.length) ∧",
    "      gather indices candidate.logical.ids = source.logical.ids.map some ∧",
    "      indices.zipIdx.countP (fun p => p.1 != p.2) = verdict.movedCount ∧",
    "      ∀ i, i ∈ verdict.changed ↔ (source.logical.values.map some)[i]? ≠",
    "        (gather indices candidate.logical.values)[i]? :=",
    "  result.alignment", "",
    "theorem positions (i : Nat) :",
    "    i ∈ verdict.changed ↔ ∃ p, source.logical.entries[i]? = some p ∧",
    "      p ∉ candidate.logical.entries :=",
    "  result.positions i", "",
    decision, "", if tokens.isSome then "" else "#print axioms uniqueTake\n#print axioms takeRows",
    "#print axioms alignment", "#print axioms positions", "#print axioms decision",
    "end ArrowKeyedCase"])


private def optionalId : Option Int → String
  | some i => s!"some ({i})"
  | none => "none"

private def batchWitness (d : Batches.Witness) : String :=
  s!"⟨{d.row}, {d.candidateRow}, ({d.id}), ({d.expectedBatch}), ({d.actualBatch}), " ++
    s!"{d.expectedSize}, {d.actualSize}, {optionalId d.missing}, {optionalId d.added}⟩"

private def firstPrediction (a : Keyed.Alignment) : String :=
  match a.verdict.changed.head?.bind fun i => a.pairs[i]? with
  | none => "theorem firstPrediction : verdict.changed = [] := rfl"
  | some p =>
    let id := Keyed.key p.1
    String.intercalate "\n" [
      s!"theorem firstPrediction : verdict.changed.head? = some {p.1.2} ∧",
      s!"    source.logical.entries[{p.1.2}]? = some (({id}), {cell p.1.1.2}) ∧",
      s!"    candidate.logical.entries[{p.2.2}]? = some (({id}), {cell p.2.1.2}) := by",
      "  refine ⟨rfl, ?_, ?_⟩",
      "  · apply Batches.physical_entry",
      "    unfold Batches.entry source sourceIds sourceValues",
      "    simp only [Replay.cells_physical]",
      "    decide +kernel",
      "  · apply Batches.physical_entry",
      "    unfold Batches.entry candidate candidateIds candidateValues",
      "    simp only [Replay.cells_physical]",
      "    decide +kernel"]

/-- The ordinary prediction proof and the batch proof share both exact
    ID descriptors. Each context witness also addresses its two outputs. -/
def renderBatches (source candidate : Keyed.Table) (left right : Chunked)
    (a : Keyed.Alignment) (r : List Batches.Witness) : Bool × String :=
  let v := a.verdict
  let (_, ordinary) := renderKeyed source candidate a
  let passed := v.changed.isEmpty && r.isEmpty
  let expected : Keyed.Table := ⟨source.ids, left⟩
  let target : Keyed.Table := ⟨candidate.ids, right⟩
  let (extra, prepare) := if inOrder expected.decode.keys then ("", "") else
    (checkpoint "sourceBatch" expected expected.decode "source" ++
      checkpoint "candidateBatch" target target.decode "candidate",
      "  rw [Batches.replayRows, sourceBatchOrder, candidateBatchOrder]\n")
  let notes := String.intercalate ", " (r.map batchWitness)
  let gate := if passed then
      "theorem batchGate : Consistent := batchDecision.mp ⟨rfl, rfl⟩"
    else
      "theorem batchGate : ¬Consistent :=\n" ++
      "  fun ok => (show ¬(verdict.changed = [] ∧ batchReport = []) by decide +kernel) " ++
      "(batchDecision.mpr ok)"
  (passed, String.intercalate "\n" [
    ordinary, "", "namespace ArrowKeyedCase", "",
    "set_option maxRecDepth 65536", "set_option maxHeartbeats 50000000", "",
    blocks "sourceBatchValues" left, "", blocks "candidateBatchValues" right, "",
    "def sourceBatch : Table := ⟨sourceIds, sourceBatchValues⟩",
    "def candidateBatch : Table := ⟨candidateIds, candidateBatchValues⟩",
    s!"def batchReport : List Batches.Witness := [{notes}]", "",
    extra ++ "theorem batchChecked : Batches.check sourceBatch candidateBatch = some batchReport := by",
    "  rw [← Batches.replay_eq]",
    "  unfold Batches.replay sourceBatch candidateBatch sourceIds candidateIds",
    "    sourceBatchValues candidateBatchValues",
    "  simp only [Replay.cells_physical]", prepare ++ "  decide +kernel", "",
    "theorem batchResult : Batches.Certified sourceBatch.logical candidateBatch.logical batchReport :=",
    "  Batches.certified batchChecked", "",
    "theorem batchColumns : (∀ c ∈ sourceBatch.logical.values, Batches.integer c) ∧",
    "    (∀ c ∈ candidateBatch.logical.values, Batches.integer c) := batchResult.columns", "",
    "theorem batchRows (i : Nat) : i ∈ batchReport.map Batches.Witness.row ↔",
    "    Batches.ChangedAt sourceBatch.logical candidateBatch.logical i := batchResult.rows i", "",
    "theorem batchOrdered : (batchReport.map Batches.Witness.row).Pairwise (· < ·) :=",
    "  batchResult.strict", "",
    "theorem batchWitness (d : Batches.Witness) (mem : d ∈ batchReport) :",
    "    Batches.Facts sourceBatch.logical candidateBatch.logical d ∧",
    "    ¬ Batches.SameMembers sourceBatch.logical candidateBatch.logical",
    "       d.expectedBatch d.actualBatch := batchResult.witness mem", "",
    "theorem batchOutputs (d : Batches.Witness) (mem : d ∈ batchReport) :",
    "    ∃ expected actual,",
    "      source.logical.entries[d.row]? = some (d.id, expected) ∧",
    "      candidate.logical.entries[d.candidateRow]? = some (d.id, actual) ∧",
    "      (d.row ∈ verdict.changed ↔ expected ≠ actual) :=",
    "  Batches.physical_outputs sourceIds candidateIds sourceValues candidateValues",
    "    sourceBatchValues candidateBatchValues batchResult result mem", "",
    "theorem batchOverlap : Batches.overlap verdict batchReport = " ++
      s!"{Batches.overlap v r} := by decide +kernel", "",
    "theorem batchJointRows (i : Nat) : i ∈ Batches.overlap verdict batchReport ↔",
    "    Batches.ChangedAt sourceBatch.logical candidateBatch.logical i ∧ i ∈ verdict.changed :=",
    "  batchResult.overlap_iff verdict i", "",
    "def Consistent : Prop := source.logical.entries.Perm candidate.logical.entries ∧",
    "    ∀ i, ¬ Batches.ChangedAt sourceBatch.logical candidateBatch.logical i", "",
    "theorem batchDecision : (verdict.changed = [] ∧ batchReport = []) ↔ Consistent :=",
    "  batchResult.joint result", "", gate, "", firstPrediction a, "",
    "#print axioms batchGate", "#print axioms batchOutputs", "#print axioms batchWitness",
    "end ArrowKeyedCase"])

end Arrow.Certificate

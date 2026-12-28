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
private def blocks (name : String) (cs : Chunked) : String :=
  let parts := cs.parts.zipIdx.map fun (c, i) =>
    let n := s!"{name}{i}"
    let v := c.view
    let items := String.intercalate ", " (c.decode.map cell)
    let code := String.intercalate "\n" [
      s!"def {n}View : View :=\n  ⟨{column v.column}, {window v.window}⟩",
      s!"def {n} : Replay.Block :=",
      s!"  ⟨⟨{n}View, (Column.validate_iff {n}View.column {n}View.window).mp (by decide +kernel)⟩,",
      s!"   [{items}], (Cell.equalList_iff _ _).mp (by decide +kernel)⟩"]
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
private def checkpoint (name : String) (table : Keyed.Table) (rows : Keyed.Rows) : String :=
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
    let refs := (List.range c.parts.length).map fun i => s!"{name}{part}{i}"
    "Replay.logical [" ++ String.intercalate ", " refs ++ "]"
  let ids := reference "Ids" table.ids
  let values := reference "Values" table.values
  String.intercalate "\n" [
    declarations,
    s!"def {name}Sorted : List Located := [{names}].flatten",
    s!"theorem {name}Order : Replay.sortKeys ⟨{ids}, {values}⟩ = {name}Sorted :=",
    "  (Replay.equalLocations_iff _ _).mp (by decide +kernel)", ""]

/-- A keyed proof includes all four physical columns, integer ID validity,
    a one-to-one gather and a characterization of every lost ID/value pair. -/
def renderKeyed (source candidate : Keyed.Table) (v : Keyed.Verdict) : Bool × String :=
  let rows := source.decode
  let (extra, prepare) := if inOrder rows.keys then ("", "") else
    (checkpoint "source" source rows ++ checkpoint "candidate" candidate candidate.decode,
      "  rw [Replay.assess, sourceOrder, candidateOrder]\n")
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
    blocks "sourceIds" source.ids, "", blocks "sourceValues" source.values, "",
    blocks "candidateIds" candidate.ids, "", blocks "candidateValues" candidate.values, "",
    "def source : Table := ⟨sourceIds, sourceValues⟩",
    "def candidate : Table := ⟨candidateIds, candidateValues⟩",
    s!"def verdict : Verdict := ⟨{v.movedCount}, {v.changed}⟩", "",
    s!"theorem statistics : source.ids.length = {source.ids.length} ∧",
    s!"    source.values.length = {source.values.length} ∧",
    s!"    candidate.ids.length = {candidate.ids.length} ∧",
    s!"    candidate.values.length = {candidate.values.length} := by decide +kernel", "",
    extra ++ "theorem checked : source.check candidate = some verdict := by",
    "  rw [← Replay.keyed_eq]",
    "  unfold Replay.keyed source candidate sourceIds sourceValues candidateIds candidateValues",
    "  simp only [Replay.cells_physical]",
    prepare ++ "  decide +kernel", "",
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
    decision, "", "#print axioms alignment", "#print axioms positions", "#print axioms decision",
    "end ArrowKeyedCase"])

end Arrow.Certificate

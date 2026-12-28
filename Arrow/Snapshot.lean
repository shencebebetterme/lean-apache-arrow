import Arrow.Certificate
import Lean.Data.Json

/-! JSON transport for local buffer snapshots. The trust boundary for the proofs
    starts at `View.check`. Parsing and rendering are tested independently. -/

open Lean

namespace Arrow.Snapshot

section
open Std.Internal.Parsec Std.Internal.Parsec.String

private def entries {α : Type} (close : Char) (p : Parser α) : Parser (Array α) := do
  ws
  if (← peek!) == close then
    skip
    return #[]
  let x ← p
  let xs ← many (skipChar ',' *> ws *> p)
  skipChar close
  return #[x] ++ xs

private def keyValue (p : Parser Json) : Parser (String × Json) := do
  skipChar '"'
  let k ← Json.Parser.str
  ws
  skipChar ':'
  ws
  return (k, ← p)

/-- A JSON subset admitting only nonnegative integer literals. Reject duplicate
    keys, including duplicate decoded strings, before interpreting the schema. -/
private def value : Nat → Parser Json
  | 0 => fail "snapshot nesting exceeds the limit"
  | fuel + 1 => do
    let c ← peek!
    let j ← if c == '{' then do
      skip
      let kv ← entries '}' (keyValue (value fuel))
      let mut obj : Std.TreeMap.Raw String Json := ∅
      for (k,v) in kv do
        if obj.contains k then fail s!"duplicate key {k}"
        obj := obj.insert k v
      pure (Json.obj obj)
    else if c == '[' then do
      skip
      pure (Json.arr (← entries ']' (value fuel)))
    else if c == '"' then do
      skip
      pure (Json.str (← Json.Parser.str))
    else if c == 'n' then do
      skipString "null"
      pure Json.null
    else if c.isDigit then do
      let n ← Json.Parser.nat
      if n ≥ 2^63 then fail "number exceeds signed 64-bit maximum"
      pure (Json.num n)
    else
      fail "expected an object, array, string, nonnegative integer, or null"
    ws
    return j

private def parseJson (src : String) : Except String Json :=
  Parser.run (ws *> value 70 <* eof) src

end

private def nibble (v : UInt8) : Except String UInt8 :=
  if 48 ≤ v && v ≤ 57 then .ok (v - 48)
  else if 65 ≤ v && v ≤ 70 then .ok (v - 55)
  else if 97 ≤ v && v ≤ 102 then .ok (v - 87)
  else .error "expected hexadecimal bytes"

private def unhex (j : Json) : Except String ByteArray := do
  let s := (← j.getStr?).toUTF8
  if s.size % 2 != 0 then throw "odd number of hex digits"
  let mut bytes := ByteArray.emptyWithCapacity (s.size / 2)
  for h : i in [:s.size / 2] do
    have hi : i < s.size / 2 := h.upper
    let high ← nibble (s[2*i]'(by omega))
    let low ← nibble (s[2*i+1]'(by omega))
    bytes := bytes.push (16 * high + low)
  return bytes

private def onlyFields (j : Json) (fields : List String) : Except String Unit := do
  for (k, _) in ← j.getObj? do
    unless fields.contains k do throw s!"unexpected field '{k}'"

private def field (j : Json) (k : String) : Except String ByteArray := do
  (unhex (← j.getObjVal? k)).mapError (fun e => s!"{k}: {e}")

private def integer? : String → Option (WordWidth × Bool)
  | "int8" => some (.w8, true)
  | "int16" => some (.w16, true)
  | "int32" => some (.w32, true)
  | "int64" => some (.w64, true)
  | "uint8" => some (.w8, false)
  | "uint16" => some (.w16, false)
  | "uint32" => some (.w32, false)
  | "uint64" => some (.w64, false)
  | _ => none

private def parseColumn (j : Json) (top : Bool) : Nat → Except String View
  | 0 => throw "column nesting exceeds 64 nodes"
  | fuel + 1 => do
    let kind ← (← j.getObjVal? "type").getStr?
    let common := ["type", "validity", "offset", "length"]
    let offset ← ((← j.getObj?).get? "offset" |>.getD 0).getNat?
    let length ← (← j.getObjVal? "length").getNat?
    let w := Window.mk offset length
    let bitmap ← if (j.getObjValD "validity").isNull then pure none
      else pure (some (← field j "validity"))
    match kind with
    | "binary" | "large_binary" =>
      onlyFields j ("data" :: "offsets" :: common)
      let width := if kind == "binary" then OffsetWidth.i32 else .i64
      let s := Segments.mk bitmap width (← field j "offsets")
      return ⟨.binary s (← field j "data"), w⟩
    | "list" | "large_list" =>
      onlyFields j ("child" :: "offsets" :: common)
      let width := if kind == "list" then OffsetWidth.i32 else .i64
      let s := Segments.mk bitmap width (← field j "offsets")
      let child ← (parseColumn (← j.getObjVal? "child") false fuel).mapError ("child: " ++ ·)
      return ⟨.list s child.window child.column, w⟩
    | "dictionary" =>
      unless top do throw "only top-level dictionaries are supported"
      onlyFields j ("index_type" :: "data" :: "dictionary" :: common)
      let keyType ← (← j.getObjVal? "index_type").getStr?
      let some (width, true) := integer? keyType
        | throw "dictionary indices must be signed integers"
      let keys := DictionaryIndices.mk bitmap width (← field j "data")
      let values ← (parseColumn (← j.getObjVal? "dictionary") false fuel).mapError
        ("dictionary: " ++ ·)
      let .binary .. := values.column | throw "dictionary values must be binary or large_binary"
      return ⟨.dictionary keys values.window values.column, w⟩
    | "bool" =>
      onlyFields j ("data" :: common)
      return ⟨.boolean bitmap (← field j "data"), w⟩
    | _ =>
      let some (width, signed) := integer? kind | throw s!"unsupported column type '{kind}'"
      onlyFields j ("data" :: common)
      return ⟨.integer bitmap width signed (← field j "data"), w⟩

private def parseSlice (j : Json) : Except String Request := do
  let #[start, count] ← j.getArr? | throw "each slice must be [start, count]"
  return ⟨← start.getNat?, ← count.getNat?⟩

private inductive Source where
  | single (v : View)
  | chunks (views : Array View)

private def sameLayout : Column → Column → Bool
  | .binary x _, .binary y _ => decide (x.width = y.width)
  | .list x _ a, .list y _ b => decide (x.width = y.width) && sameLayout a b
  | .dictionary x _ a, .dictionary y _ b => decide (x.width = y.width) && sameLayout a b
  | .boolean _ _, .boolean _ _ => true
  | .integer _ x p _, .integer _ y q _ => decide (x = y ∧ p = q)
  | _, _ => false

/-- For comparisons, keys can be remapped, widened or decoded away entirely. -/
private def valueLayout : Column → Column
  | .dictionary _ _ values => values
  | c => c

private def parseSource (j : Json) (extra : List String) : Except String Source := do
  if (← j.getObj?).contains "chunks" then
    onlyFields j ("chunks" :: extra)
    let chunks ← (← j.getObjVal? "chunks").getArr?
    let mut views : Array View := #[]
    for chunk in chunks do
      let label := s!"chunks[{views.size}]"
      let v ← (parseColumn chunk true 64).mapError (fun e => s!"{label}: {e}")
      if let some first := views[0]? then
        unless sameLayout first.column v.column do throw s!"{label}: incompatible layout"
      views := views.push v
    return .chunks views
  else
    onlyFields j ("column" :: extra)
    let v ← (parseColumn (← j.getObjVal? "column") true 64).mapError ("column: " ++ ·)
    return .single v

private def parse (src : String) (needsCandidate : Bool) : Except String (Source × Plan × Option Source) := do
  let j ← parseJson src
  let obj ← j.getObj?
  let slices := (obj.get? "slices").getD (.arr #[])
  let plan ← (← slices.getArr?).toList.mapM parseSlice
  let source ← parseSource j ["slices", "candidate"]
  if let some other := obj.get? "candidate" then
    let candidate ← (parseSource other []).mapError ("candidate: " ++ ·)
    return (source, plan, some candidate)
  if needsCandidate then throw "--diff-limit requires a candidate"
  return (source, plan, none)

private def hex (data : List UInt8) : String :=
  data.foldl (fun s b => (s.push (b.toNat / 16).digitChar).push (b.toNat % 16).digitChar) ""

private def toValue : Cell → Json
  | .null => .null
  | .binary data => .str (hex data)
  | .integer v => .num v
  | .boolean v => .bool v
  | .list values => .arr (values.map toValue).toArray

private def address (i : Nat) : Json := .arr #[(i / 8 : Nat), (i % 8 : Nat)]
private def bounds (start stop : Nat) : Json := .arr #[start, stop]

private def traceRow (c : Column) (i : Nat) : Json :=
  let bitmap := if c.validity.isSome then address i else Json.null
  let extra : List (String × Json) := match c with
    | .binary s _ => [("bytes", bounds (s.boundary i) (s.boundary (i+1)))]
    | .list s cw _ =>
      [("children", bounds (s.boundary i) (s.boundary (i+1))),
       ("physical_children", bounds (cw.offset + s.boundary i) (cw.offset + s.boundary (i+1)))]
    | .dictionary keys dw values =>
      let entry := if keys.validity.valid i then traceRow values (dw.offset + keys.slot i) else Json.null
      [("bytes", bounds (i * keys.width.bytes) ((i+1) * keys.width.bytes)),
       ("dictionary", entry), ("decoded_valid", c.decodedValid i)]
    | .boolean _ _ => [("value_bit", address i)]
    | .integer _ width _ _ => [("bytes", bounds (i * width.bytes) ((i+1) * width.bytes))]
  Json.mkObj ([("index", (i : Json)), ("valid", c.validity.valid i), ("validity_bit", bitmap)] ++ extra)

private def problem (path : String) : Fault → Json
  | .child f => problem (path ++ ".child") f
  | .dictionary f => problem (path ++ ".dictionary") f
  | f =>
    let (code, msg) := match f with
      | .shortValidity n => ("short_validity", s!"bitmap must cover {n} slots")
      | .shortBits n b => ("short_bits", s!"need {n} data bits, got {b*8}")
      | .shortValues n b => ("short_values", s!"need {n} bytes, got {b}")
      | .shortOffsets n b => ("short_offsets", s!"need {n} offset bytes, got {b}")
      | .negativeOffset i => ("negative_offset", s!"offset[{i}] has the sign bit set")
      | .outOfBounds i x cap => ("offset_out_of_bounds", s!"offset[{i}] = {x} exceeds {cap}")
      | .descending i a b => ("descending_offsets", s!"offset[{i}] = {a} > offset[{i+1}] = {b}")
      | .negativeIndex i => ("negative_index", s!"index[{i}] is negative")
      | .indexOutOfBounds i key n =>
        ("index_out_of_bounds", s!"index[{i}] = {key} is outside a dictionary of length {n}")
      | .child _ => ("child", "invalid child")
      | .dictionary _ => ("dictionary", "invalid dictionary")
    Json.mkObj [("code", code), ("path", path), ("message", msg)]

private def failure (e : Json) : Json :=
  Json.mkObj [("ok", false), ("error", e)]

private def checkChunks (path : String) (views : Array View) : Except Json Chunked := do
  let mut checked := #[]
  for v in views do
    match v.check with
    | .error f => throw (problem s!"{path}chunks[{checked.size}]" f)
    | .ok c => checked := checked.push c
  return ⟨checked.toList⟩

private def nullFields (cs : Chunked) : List (String × Json) :=
  let fields : List (String × Json) := [("null_count", cs.encodedNullCount)]
  if cs.parts.any (fun c => c.view.column.isDictionary) then
    ("decoded_null_count", cs.nullCount) :: fields
  else fields

private def renderChunks (cs : Chunked) (steps : Plan) (summary trace : Bool) : Json := Id.run do
  let result := cs.slice steps
  let windows := result.parts.map fun c => bounds c.view.window.offset c.view.window.length
  let mut fields : List (String × Json) := [("ok", true), ("chunks", Json.arr windows.toArray),
    ("offset", (cs.selection steps).offset), ("length", result.length)]
  fields := nullFields result ++ fields
  if !summary then fields := ("values", Json.arr (result.decode.map toValue).toArray) :: fields
  if trace then
    let rows := result.parts.zipIdx.flatMap fun (c, idx) =>
      c.view.window.collect fun i =>
        (traceRow c.view.column i).mergeObj (Json.mkObj [("chunk", idx)])
    fields := ("trace", Json.arr rows.toArray) :: fields
  return Json.mkObj fields

private def asChunks (path : String) : Source → Except Json Chunked
  | .chunks views => checkChunks path views
  | .single v => do
    let c ← v.check.mapError (problem (path ++ "column"))
    return ⟨[c]⟩

private def location (cs : Chunked) (row : Nat) : Json := Id.run do
  let mut n := row
  for (c, idx) in cs.parts.zipIdx do
    let w := c.view.window
    if n < w.length then
      return (traceRow c.view.column (w.offset + n)).mergeObj (Json.mkObj [("chunk", idx)])
    n := n - w.length
  return Json.null

private def reportSide (cs : Chunked) (idx : Nat) (entry : Option Cell)
    (summary trace : Bool) : Json := Id.run do
  let some v := entry | return Json.mkObj [("present", false)]
  let mut fields : List (String × Json) := [("present", true), ("null", v.isNull)]
  if trace then
    fields := ("address", location cs idx) :: fields
    if !summary then fields := ("value", toValue v) :: fields
  return Json.mkObj fields

private def diffFields (result : DiffReport) : Json := Json.mkObj [
  ("expected_length", result.expectedLength), ("actual_length", result.actualLength),
  ("mismatch_count", result.mismatchCount), ("rows", toJson result.rows)]

private def comparisonInputs (source candidate : Source) : Except Json (Chunked × Chunked) := do
  let x ← asChunks "" source
  let y ← asChunks "candidate." candidate
  if let (some a, some b) := (x.parts.head?, y.parts.head?) then
    unless sameLayout (valueLayout a.view.column) (valueLayout b.view.column) do
      throw (Json.mkObj [("code", "layout_mismatch"), ("message", "incompatible candidate layout")])
  return (x, y)

/-- Compare the very same validated snapshots as the JSON API. Only an
    explicit request for a proof can expose all physical bytes. -/
def certificate (src : String) : Except String (Bool × String) := do
  let (source, steps, other) ← parse src false
  let some candidate := other | throw "--emit-lean requires a candidate"
  let (x, y) ← (comparisonInputs source candidate).mapError Json.compress
  return Certificate.render x steps y

/-- A comparison always reads both logical results. Reveal row contents only on request. -/
private def compareResults (source : Source) (steps : Plan) (candidate : Source)
    (summary trace : Bool) (diffLimit : Option Nat) : Except Json (Bool × Json) := do
  let (x, y) ← comparisonInputs source candidate
  let (first, extra) : Option Difference × List (String × Json) := match diffLimit with
    | none => (x.compareSlice steps y, [])
    | some limit =>
      let result := x.diffSlice steps y limit
      (result.first, [("diff", diffFields result)])
  match first with
  | none =>
    return (true, Json.mkObj ([("ok", (true : Json)), ("matches", true), ("length", y.length)] ++
      nullFields y ++ extra))
  | some d =>
    let err := Json.mkObj [("code", "row_mismatch"), ("row", d.index),
      ("message", s!"first mismatch at result row {d.index}"),
      ("expected", reportSide (x.slice steps) d.index d.expected summary trace),
      ("actual", reportSide y d.index d.actual summary trace)]
    return (false, Json.mkObj ([("ok", (false : Json)), ("error", err)] ++ extra))

/-- Validate the complete declared snapshot before taking any subview.
    An explicit limit requests a full comparison, including when the limit is zero. -/
def runWithDiff (src : String) (summary trace : Bool) (diffLimit : Option Nat) : Bool × Json :=
  match parse src diffLimit.isSome with
  | .error e => (false, failure (Json.mkObj [("code", "input"), ("message", e)]))
  | .ok (source, steps, some candidate) =>
    match compareResults source steps candidate summary trace diffLimit with
    | .error e => (false, failure e)
    | .ok report => report
  | .ok (.chunks views, steps, none) =>
    match checkChunks "" views with
    | .error err => (false, failure err)
    | .ok cs => (true, renderChunks cs steps summary trace)
  | .ok (.single v, steps, none) =>
    match v.check with
    | .error f => (false, failure (problem "column" f))
    | .ok checked => Id.run do
      let result := checked.slice steps
      let w := result.view.window
      let mut fields : List (String × Json) := [("ok", true), ("offset", w.offset),
        ("length", w.length)]
      fields := nullFields ⟨[result]⟩ ++ fields
      if !summary then fields := ("values", Json.arr (result.decode.map toValue).toArray) :: fields
      if trace then fields := ("trace", Json.arr (w.collect (traceRow result.view.column)).toArray) :: fields
      return (true, Json.mkObj fields)

/-- Default to an early exit at the first unequal row. -/
def run (src : String) (summary trace : Bool) : Bool × Json :=
  runWithDiff src summary trace none

/-! Sample-keyed comparisons. All four columns are independently validated.
    The original positional comparison and its snapshot schema are unchanged. -/

private def tableSources (j : Json) (batches : Bool) : Except String (Source × Source) := do
  onlyFields j (if batches then ["ids", "values", "batch_ids"] else ["ids", "values"])
  let ids ← (parseSource (← j.getObjVal? "ids") []).mapError ("ids: " ++ ·)
  let values ← (parseSource (← j.getObjVal? "values") []).mapError ("values: " ++ ·)
  return (ids, values)

private def inputProblem (msg : String) : Json :=
  Json.mkObj [("code", "input"), ("message", msg)]

private def readTable (side : String) (j : Json) (batches : Bool) : Except Json Keyed.Table := do
  let data ← (j.getObjVal? side >>= (tableSources · batches)).mapError (fun e => inputProblem (side ++ ": " ++ e))
  let ids ← asChunks (side ++ ".ids.") data.1
  if let some c := ids.parts.head? then
    let .integer .. := c.view.column
      | throw (inputProblem (side ++ ".ids requires an integer column"))
  let values ← asChunks (side ++ ".values.") data.2
  return ⟨ids, values⟩

private def sideName : Keyed.Side → String
  | .expected => "expected"
  | .candidate => "candidate"

private def keyProblem : Keyed.Issue → Json
  | .ragged s n m =>
    Json.mkObj [("code", "column_length"), ("side", sideName s),
      ("id_length", n), ("value_length", m), ("message", "ID and value lengths differ")]
  | .invalidId s i =>
    Json.mkObj [("code", "null_id"), ("side", sideName s), ("row", i),
      ("message", "a null ID cannot identify a row")]
  | .duplicate s i j =>
    Json.mkObj [("code", "duplicate_id"), ("side", sideName s), ("first_row", i), ("row", j),
      ("message", "a repeated ID prevents a one-to-one join")]
  | .missing i =>
    Json.mkObj [("code", "missing_id"), ("side", "expected"), ("row", i),
      ("message", "this ID is absent from the candidate")]
  | .unexpected j =>
    Json.mkObj [("code", "unexpected_id"), ("side", "candidate"), ("row", j),
      ("message", "this ID is absent from the expected table")]

/-- ID comparisons also accept widened integer predictions. Both sides
    decode to mathematical integers before comparison, without casting. -/
private def compatiblePrediction : Column → Column → Bool
  | .integer .., .integer .. => true
  | a, b => sameLayout (valueLayout a) (valueLayout b)

private def readAlignedJson (j : Json) (batches : Bool) :
    Except Json (Keyed.Table × Keyed.Table × Keyed.Alignment) := do
  let _ ← (onlyFields j ["expected", "candidate"]).mapError inputProblem
  let x ← readTable "expected" j batches
  let y ← readTable "candidate" j batches
  if let (some a, some b) := (x.values.parts.head?, y.values.parts.head?) then
    unless compatiblePrediction a.view.column b.view.column do
      throw (Json.mkObj [("code", "layout_mismatch"), ("message", "incompatible prediction layout")])
  let alignment ← (x.align y).mapError keyProblem
  return (x, y, alignment)

private def readAligned (src : String) :
    Except Json (Keyed.Table × Keyed.Table × Keyed.Alignment) := do
  readAlignedJson (← (parseJson src).mapError inputProblem) false

private def validateTokens (side : String) (xs : Chunked) : Except Json Unit := do
  unless Tokens.profile xs do
    throw (Json.mkObj [("code", "token_layout"), ("side", side),
      ("message", "tokens require List or LargeList with an int32 child")])
  for (row, i) in xs.decode.zipIdx do
    let .list items := row
      | throw (Json.mkObj [("code", "null_sequence"), ("side", side), ("row", i),
          ("message", "a null token list is not an empty generation")])
    for (token, k) in items.zipIdx do
      unless Tokens.isToken token do
        let code := if token.isNull then "null_token" else "negative_token"
        throw (Json.mkObj [("code", code), ("side", side), ("row", i), ("index", k),
          ("message", "each visible token must be a nonnegative int32")])

private def readTokenReport (x y : Keyed.Table) (a : Keyed.Alignment) (tokens : Bool) :
    Except Json (Option Tokens.Report) := do
  if !tokens then return none
  validateTokens "expected" x.values
  validateTokens "candidate" y.values
  return some (Tokens.summarize a)

private def tokenKind : Tokens.Kind → String
  | .substitution => "substitution"
  | .earlyStop => "early_stop"
  | .extraSuffix => "extra_suffix"

private def tokenWitness (d : Tokens.Witness) (reveal : Bool) : Json :=
  let details : List (String × Json) := [
    ("row", d.row), ("candidate_row", d.candidateRow), ("index", d.index),
    ("kind", tokenKind d.kind), ("expected_length", d.expectedLength),
    ("actual_length", d.actualLength)]
  if reveal then Json.mkObj (("id", d.id) :: ("expected", toJson d.expected) ::
    ("actual", toJson d.actual) :: details)
  else Json.mkObj details

/-- The missing side of a strict prefix has no physical token address. -/
private def tokenAddress (xs : Chunked) (row k : Nat) : Json := Id.run do
  let mut j := row
  for (c, idx) in xs.parts.zipIdx do
    let w := c.view.window
    if j < w.length then
      let .list s cw _ := c.view.column | return .null
      let i := w.offset + j
      if k ≥ (s.span i).length then return .null
      let pos := Tokens.physicalIndex s cw i k
      return Json.mkObj [("chunk", idx), ("parent_index", i), ("child_offset", cw.offset),
        ("children", bounds (s.boundary i) (s.boundary (i+1))), ("index", pos),
        ("bytes", bounds (4*pos) (4*(pos+1)))]
    j := j - w.length
  return .null

private def tokenFields (x y : Chunked) (report : Tokens.Report)
    (summary trace : Bool) (limit : Nat) : Json := Id.run do
  let changed := report.changes
  let render := fun d => tokenWitness d (trace && !summary)
  let mut fields : List (String × Json) := [
    ("expected_count", report.expectedCount), ("actual_count", report.actualCount),
    ("substitution_count", report.count .substitution), ("early_stop_count", report.count .earlyStop),
    ("extra_suffix_count", report.count .extraSuffix),
    ("first", toJson (changed.head?.map render)),
    ("changes", Json.arr ((changed.take limit).map render).toArray)]
  if trace then
    if let some first := changed.head? then
      let addresses := Json.mkObj [
        ("expected", tokenAddress x first.row first.index),
        ("actual", tokenAddress y first.candidateRow first.index)]
      fields := ("addresses", addresses) :: fields
  return Json.mkObj fields

def certificateKeyed (src : String) (tokens : Bool := false) : Except String (Bool × String) := do
  let (x, y, aligned) ← (readAligned src).mapError Json.compress
  let report ← (readTokenReport x y aligned tokens).mapError Json.compress
  return Certificate.renderKeyed x y aligned.verdict report

/-- Unlike a value mismatch (status 1), invalid IDs yield no comparison
    and return status 2. A summary never emits IDs or prediction payloads. -/
def runKeyed (src : String) (summary trace : Bool) (limit : Nat)
    (takeIndices : Bool := false) (tokens : Bool := false) : UInt32 × Json := Id.run do
  match readAligned src with
  | .error e => return (2, failure e)
  | .ok (x, y, aligned) =>
    let tokenReport ← match readTokenReport x y aligned tokens with
      | .error e => return (2, failure e)
      | .ok r => pure r
    let report := aligned.diff limit
    let fields : List (String × Json) :=
      [("moved_count", aligned.movedCount), ("diff", diffFields report)]
    let fields := if takeIndices then
      ("take_indices", toJson aligned.positions) :: fields
    else fields
    let fields := match tokenReport with
      | none => fields
      | some r => ("tokens", tokenFields x.values y.values r summary trace limit) :: fields
    match report.first with
    | none => return (0, Json.mkObj (("ok", true) :: ("matches", true) :: fields))
    | some d =>
      let some pair := aligned.pairs[d.index]?
        | return (2, failure (inputProblem "invalid alignment result"))
      let j := pair.2.2
      let mut details : List (String × Json) := [
        ("code", "row_mismatch"), ("row", d.index), ("candidate_row", j),
        ("message", "different predictions for the same ID"),
        ("expected", reportSide x.values d.index d.expected (summary || tokens) trace),
        ("actual", reportSide y.values j d.actual (summary || tokens) trace)]
      if trace && !summary && !tokens then details := ("id", Keyed.key pair.1) :: details
      return (1, Json.mkObj (("ok", false) :: ("matches", false) ::
        ("error", Json.mkObj details) :: fields))


private def readBatchIds (side : String) (j : Json) (rows : Nat) : Except Json Chunked := do
  let get := do
    let table ← j.getObjVal? side
    parseSource (← table.getObjVal? "batch_ids") []
  let source ← get.mapError fun msg => inputProblem (side ++ ".batch_ids: " ++ msg)
  let cs ← asChunks (side ++ ".batch_ids.") source
  if let some c := cs.parts.head? then
    let .integer .. := c.view.column
      | throw (Json.mkObj [("code", "batch_layout"), ("side", side),
          ("message", "batch IDs must be integers")])
  unless cs.length = rows do
    throw (Json.mkObj [("code", "batch_length"), ("side", side),
      ("id_length", rows), ("batch_length", cs.length),
      ("message", "batch and sample ID lengths differ")])
  for (v, i) in cs.decode.zipIdx do
    unless Batches.integer v do
      throw (Json.mkObj [("code", "null_batch_id"), ("side", side), ("row", i),
        ("message", "a null cannot identify an execution batch")])
  return cs

private structure BatchCase where
  source : Keyed.Table
  candidate : Keyed.Table
  left : Chunked
  right : Chunked
  outputs : Keyed.Alignment
  changes : List Batches.Witness

private def batchCase (src : String) : Except Json BatchCase := do
  let j ← (parseJson src).mapError inputProblem
  let (x, y, output) ← readAlignedJson j true
  let left ← readBatchIds "expected" j x.ids.length
  let right ← readBatchIds "candidate" j y.ids.length
  let joined ← (Keyed.Table.align ⟨x.ids, left⟩ ⟨y.ids, right⟩).mapError keyProblem
  return ⟨x, y, left, right, output, Batches.changes joined⟩

def certificateBatches (src : String) : Except String (Bool × String) := do
  let c ← (batchCase src).mapError Json.compress
  return Certificate.renderBatches c.source c.candidate c.left c.right c.outputs c.changes

private def batchWitness (d : Batches.Witness) (reveal : Bool) : Json :=
  let fields : List (String × Json) := [
    ("row", d.row), ("candidate_row", d.candidateRow),
    ("expected_size", d.expectedSize), ("actual_size", d.actualSize),
    ("lost_peer", d.missing.isSome), ("gained_peer", d.added.isSome)]
  if !reveal then Json.mkObj fields
  else Json.mkObj ([
    ("id", toJson d.id), ("expected_batch", toJson d.expectedBatch), ("actual_batch", toJson d.actualBatch),
    ("missing_id", toJson d.missing), ("added_id", toJson d.added)] ++ fields)

private def batchFields (c : BatchCase) (reveal : Bool) (limit : Nat) : Json :=
  let joint := Batches.overlap c.outputs.verdict c.changes
  let firstJoint := joint.head?.bind fun i => c.changes.find? fun d => d.row == i
  let render := fun d => batchWitness d reveal
  let visible := c.changes.take limit
  Json.mkObj [
    ("mismatch_count", c.changes.length), ("rows", toJson (visible.map Batches.Witness.row)),
    ("changes", Json.arr ((visible.map render).toArray)),
    ("first", toJson (c.changes.head?.map render)),
    ("overlap_count", joint.length), ("overlap_rows", toJson (joint.take limit)),
    ("first_overlap", toJson (firstJoint.map render))]

/-- The output diff and the membership diff are independent. The batch
    gate passes only when both are empty. -/
def runBatches (src : String) (summary trace : Bool) (limit : Nat) (takeIndices : Bool) :
    UInt32 × Json := Id.run do
  let c ← match batchCase src with
    | .error e => return (2, failure e)
    | .ok c => pure c
  let report := c.outputs.diff limit
  let pass := report.first.isNone && c.changes.isEmpty
  let mut fields : List (String × Json) := [
    ("ok", pass), ("matches", pass), ("predictions_match", report.first.isNone),
    ("batches_match", c.changes.isEmpty), ("moved_count", c.outputs.movedCount),
    ("diff", diffFields report), ("batches", batchFields c (trace && !summary) limit)]
  if takeIndices then fields := ("take_indices", toJson c.outputs.positions) :: fields
  if let some d := report.first then
    let some pair := c.outputs.pairs[d.index]?
      | return (2, failure (inputProblem "invalid alignment result"))
    let j := pair.2.2
    let mut note : List (String × Json) := [
      ("row", d.index), ("candidate_row", j),
      ("expected", reportSide c.source.values d.index d.expected summary trace),
      ("actual", reportSide c.candidate.values j d.actual summary trace)]
    if trace && !summary then note := ("id", Keyed.key pair.1) :: note
    fields := ("first_prediction", Json.mkObj note) :: fields
  if pass then return (0, Json.mkObj fields)
  let error := if c.changes.isEmpty then
    Json.mkObj [("code", "row_mismatch"), ("message", "different predictions for the same ID")]
  else
    Json.mkObj [("code", "batch_mismatch"), ("message", "a sample ran with different batch members")]
  return (1, Json.mkObj (("error", error) :: fields))

/-- Each model contributes two independently chunked integer tables. -/
def readPanel (src : String) : Except Json (Keyed.Table × List Panel.Track) := do
  let read := fun (name : String) (obj : Json) => do
    let table ← readTable name obj false
    for c in table.values.parts do
      let .integer .. := c.view.column
        | throw (inputProblem (name ++ ".values requires integers"))
    for cell in table.values.decode do
      unless Batches.integer cell do throw (inputProblem (name ++ ".values has a null answer"))
    pure table
  let j ← (parseJson src).mapError inputProblem
  let _ ← (onlyFields j ["gold", "models"]).mapError inputProblem
  let gold ← read "gold" j
  let tracks ← (j.getObjVal? "models" >>= Json.getArr?).mapError inputProblem
  if tracks.isEmpty then throw (inputProblem "a panel needs at least one model")
  let mut result := #[]
  for obj in tracks do
    let _ ← (onlyFields obj ["baseline", "candidate"]).mapError inputProblem
    let a ← read "baseline" obj
    let b ← read "candidate" obj
    result := result.push (Panel.Track.mk a b)
  return (gold, result.toList)

end Arrow.Snapshot

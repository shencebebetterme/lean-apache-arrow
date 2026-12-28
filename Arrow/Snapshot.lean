import Arrow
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

private def parseColumn (j : Json) : Nat → Except String View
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
      let child ← (parseColumn (← j.getObjVal? "child") fuel).mapError ("child: " ++ ·)
      return ⟨.list s child.window child.column, w⟩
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
  | .boolean _ _, .boolean _ _ => true
  | .integer _ x p _, .integer _ y q _ => decide (x = y ∧ p = q)
  | _, _ => false

private def parse (src : String) : Except String (Source × Plan) := do
  let j ← parseJson src
  let obj ← j.getObj?
  let slices := (obj.get? "slices").getD (.arr #[])
  let plan ← (← slices.getArr?).toList.mapM parseSlice
  if obj.contains "chunks" then
    onlyFields j ["chunks", "slices"]
    let chunks ← (← j.getObjVal? "chunks").getArr?
    let mut views : Array View := #[]
    for chunk in chunks do
      let label := s!"chunks[{views.size}]"
      let v ← (parseColumn chunk 64).mapError (fun e => s!"{label}: {e}")
      if let some first := views[0]? then
        unless sameLayout first.column v.column do throw s!"{label}: incompatible layout"
      views := views.push v
    return (.chunks views, plan)
  else
    onlyFields j ["column", "slices"]
    let v ← (parseColumn (← j.getObjVal? "column") 64).mapError ("column: " ++ ·)
    return (.single v, plan)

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
    | .boolean _ _ => [("value_bit", address i)]
    | .integer _ width _ _ => [("bytes", bounds (i * width.bytes) ((i+1) * width.bytes))]
  Json.mkObj ([("index", (i : Json)), ("valid", c.validity.valid i), ("validity_bit", bitmap)] ++ extra)

private def problem (path : String) : Fault → Json
  | .child f => problem (path ++ ".child") f
  | f =>
    let (code, msg) := match f with
      | .shortValidity n => ("short_validity", s!"bitmap must cover {n} slots")
      | .shortBits n b => ("short_bits", s!"need {n} data bits, got {b*8}")
      | .shortValues n b => ("short_values", s!"need {n} bytes, got {b}")
      | .shortOffsets n b => ("short_offsets", s!"need {n} offset bytes, got {b}")
      | .negativeOffset i => ("negative_offset", s!"offset[{i}] has the sign bit set")
      | .outOfBounds i x cap => ("offset_out_of_bounds", s!"offset[{i}] = {x} exceeds {cap}")
      | .descending i a b => ("descending_offsets", s!"offset[{i}] = {a} > offset[{i+1}] = {b}")
      | .child _ => ("child", "invalid child")
    Json.mkObj [("code", code), ("path", path), ("message", msg)]

private def failure (e : Json) : Json :=
  Json.mkObj [("ok", false), ("error", e)]

private def checkChunks (views : Array View) : Except Json Chunked := do
  let mut checked := #[]
  for v in views do
    match v.check with
    | .error f => throw (problem s!"chunks[{checked.size}]" f)
    | .ok c => checked := checked.push c
  return ⟨checked.toList⟩

private def renderChunks (cs : Chunked) (steps : Plan) (summary trace : Bool) : Json := Id.run do
  let result := cs.slice steps
  let windows := result.parts.map fun c => bounds c.view.window.offset c.view.window.length
  let mut fields : List (String × Json) := [("ok", true), ("chunks", Json.arr windows.toArray),
    ("offset", (cs.selection steps).offset), ("length", result.length), ("null_count", result.nullCount)]
  if !summary then fields := ("values", Json.arr (result.decode.map toValue).toArray) :: fields
  if trace then
    let rows := result.parts.zipIdx.flatMap fun (c, idx) =>
      c.view.window.collect fun i =>
        (traceRow c.view.column i).mergeObj (Json.mkObj [("chunk", idx)])
    fields := ("trace", Json.arr rows.toArray) :: fields
  return Json.mkObj fields

/-- Validate the complete declared snapshot before taking any subview. -/
def run (src : String) (summary trace : Bool) : Bool × Json :=
  match parse src with
  | .error e => (false, failure (Json.mkObj [("code", "input"), ("message", e)]))
  | .ok (.chunks views, steps) =>
    match checkChunks views with
    | .error err => (false, failure err)
    | .ok cs => (true, renderChunks cs steps summary trace)
  | .ok (.single v, steps) =>
    match v.check with
    | .error f => (false, failure (problem "column" f))
    | .ok checked => Id.run do
      let result := checked.slice steps
      let w := result.view.window
      let mut fields : List (String × Json) := [("ok", true), ("offset", w.offset),
        ("length", w.length), ("null_count", result.nullCount)]
      if !summary then fields := ("values", Json.arr (result.decode.map toValue).toArray) :: fields
      if trace then fields := ("trace", Json.arr (w.collect (traceRow result.view.column)).toArray) :: fields
      return (true, Json.mkObj fields)

end Arrow.Snapshot

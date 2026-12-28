import Arrow.Snapshot

private def usage := String.intercalate "\n" [
  "Usage: arrow-slice [--summary] [--trace] [--diff-limit N] [FILE|-]",
  "       arrow-slice [--summary] [--trace] [--diff-limit N] --jsonl",
  "       arrow-slice --emit-lean [FILE|-]",
  "",
  "Read one snapshot from a file or stdin. Add a candidate to compare rows.",
  "--jsonl reads one snapshot per line from stdin and reports failures per line.",
  "--summary omits materialized values. --trace reports physical addresses.",
  "--diff-limit N requires a candidate, counts all unequal rows and lists the first N.",
  "N=0 omits indices from the list and keeps the first witness. See docs/protocol.md.",
  "--emit-lean writes a proof for one comparison, including ALL buffers and masked bytes.",
  "Replay with Lean. Status 0 for equal, 1 for different, 2 if no proof was emitted."]

private structure Options where
  summary : Bool := false
  trace : Bool := false
  stream : Bool := false
  emitLean : Bool := false
  diffLimit : Option Nat := none
  file : Option String := none

private def options (args : List String) : Option Options := do
  let mut opts : Options := {}
  let mut needLimit := false
  for arg in args do
    if needLimit then
      let n ← arg.toNat?
      guard (n < 2^63)
      opts := { opts with diffLimit := some n }
      needLimit := false
    else
      match arg with
      | "--diff-limit" =>
        guard opts.diffLimit.isNone
        needLimit := true
      | "--summary" => opts := { opts with summary := true }
      | "--trace" => opts := { opts with trace := true }
      | "--jsonl" => opts := { opts with stream := true }
      | "--emit-lean" =>
        guard (!opts.emitLean)
        opts := { opts with emitLean := true }
      | _ =>
        guard (opts.file.isNone && (arg == "-" || !arg.startsWith "-"))
        opts := { opts with file := some arg }
  guard (!needLimit && !(opts.stream && opts.file.isSome))
  guard (!(opts.emitLean && (opts.stream || opts.trace || opts.summary || opts.diffLimit.isSome)))
  return opts

private def process (text : String) (opts : Options) : IO Bool := do
  let (ok, response) := Arrow.Snapshot.runWithDiff text opts.summary opts.trace opts.diffLimit
  IO.println response.compress
  return ok

def main (args : List String) : IO UInt32 := do
  if args.contains "--help" || args.contains "-h" then
    IO.println usage
    return 0
  let some opts := options args | do
    IO.eprintln usage
    return 2
  try
    if opts.stream then
      let stdin ← IO.getStdin
      let stdout ← IO.getStdout
      repeat
        let line ← stdin.getLine
        if line.isEmpty then break
        let _ ← process line opts
        stdout.flush
      return 0
    let input ← match opts.file with
      | none | some "-" => (← IO.getStdin).readToEnd
      | some name => IO.FS.readFile name
    if opts.emitLean then
      match Arrow.Snapshot.certificate input with
      | .error message =>
        IO.eprintln s!"arrow-slice: {message}"
        return 2
      | .ok (same, proof) =>
        IO.println proof
        return if same then 0 else 1
    return if ← process input opts then 0 else 1
  catch e =>
    IO.eprintln s!"arrow-slice: {e}"
    return 2

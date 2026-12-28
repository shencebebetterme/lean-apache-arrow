import Arrow.Snapshot

private def usage := "Usage: arrow-slice [--summary] [--trace] [FILE|-]\n       arrow-slice [--summary] [--trace] --jsonl\n\nRead one snapshot from a file or stdin. Add a candidate to compare rows.\n--jsonl reads one snapshot per line\nfrom stdin and reports failures per line. --summary omits materialized values.\n--trace explains each output slot's physical addresses. See docs/protocol.md."

private def process (text : String) (summary trace : Bool) : IO Bool := do
  let (ok, response) := Arrow.Snapshot.run text summary trace
  IO.println response.compress
  return ok

def main (args : List String) : IO UInt32 := do
  if args.contains "--help" || args.contains "-h" then
    IO.println usage
    return 0
  let summary := args.contains "--summary"
  let trace := args.contains "--trace"
  let stream := args.contains "--jsonl"
  let files := args.filter fun a => !(["--jsonl", "--summary", "--trace"].contains a)
  if files.length > 1 || (stream && !files.isEmpty) ||
      files.any (fun a => a.startsWith "-" && a != "-") then
    IO.eprintln usage
    return 2
  try
    if stream then
      let stdin ← IO.getStdin
      let stdout ← IO.getStdout
      repeat
        let line ← stdin.getLine
        if line.isEmpty then break
        let _ ← process line summary trace
        stdout.flush
      return 0
    let input ← match files with
      | [] | ["-"] => (← IO.getStdin).readToEnd
      | name :: _ => IO.FS.readFile name
    return if ← process input summary trace then 0 else 1
  catch e =>
    IO.eprintln s!"arrow-slice: {e}"
    return 2

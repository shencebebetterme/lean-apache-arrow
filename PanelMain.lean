import Arrow.Snapshot

/-! Native transport for complete multi-model migration matrices.
    Use --rows only when the caller may receive the full answer key. -/

open Lean Arrow.Panel

private def usage := String.intercalate "\n" [
  "Usage: arrow-panel [--rows] [FILE|-]",
  "Read gold and paired baseline/candidate model tables from one buffer snapshot.",
  "--rows reveals every ID, gold label, prediction and physical input position.",
  "Status 0 for a complete audit, 2 for invalid input. See docs/panel.md."]

private def label : Arrow.Cell → Json
  | .integer n => toJson n
  | _ => .null

private def name : Event → String
  | .retained => "retained"
  | .missed => "missed"
  | .gain => "gain"
  | .loss => "loss"
  | .replacement => "replacement"

private def agreement : Agreement → String
  | .sameChoice => "same_choice"
  | .newChoice => "new_choice"
  | .split => "split"
  | .converged => "converged"
  | .neither => "neither"

private def line (row : List Vote) : Json :=
  match row with
  | [] => .null
  | v :: _ =>
    let o := outcome row
    Json.mkObj [
      ("id", toJson v.id), ("gold", label v.gold),
      ("baseline", toJson (row.map fun x => label x.baseline)),
      ("candidate", toJson (row.map fun x => label x.candidate)),
      ("baseline_rows", toJson (row.map Vote.baselineRow)),
      ("candidate_rows", toJson (row.map Vote.candidateRow)),
      ("events", toJson (row.map fun x => name x.event)),
      ("changed", o.changed), ("mixed", o.mixed), ("opposite", o.opposite),
      ("baseline_unanimous", o.before), ("candidate_unanimous", o.after),
      ("agreement", agreement o.agreement)]

private def run (text : String) (rows : Bool) : Except Json Json := do
  let (gold, tracks) ← Arrow.Snapshot.readPanel text
  let some matrix := Arrow.Panel.join gold tracks
    | throw (Json.mkObj [("code", "alignment"), ("message",
        "each table must use unique non-null integer IDs and the same key set as gold")])
  let outcomes := matrix.map outcome
  let result : List (String × Json) := [
    ("ok", true), ("questions", matrix.length), ("models", tracks.length),
    ("stable", outcomes.countP fun r => r.changed == 0),
    ("mixed", outcomes.countP Outcome.mixed), ("opposite", outcomes.countP Outcome.opposite),
    ("all_changed", outcomes.countP fun r => r.changed == tracks.length),
    ("baseline_unanimous", outcomes.countP Outcome.before),
    ("candidate_unanimous", outcomes.countP Outcome.after)]
  return Json.mkObj (if rows then ("rows", toJson (matrix.map line)) :: result else result)

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] || args == ["-h"] then
    IO.println usage
    return 0
  let rows := args.head? == some "--rows"
  let rest := if rows then args.drop 1 else args
  let file := rest.head?.getD "-"
  if rest.length > 1 || (file.startsWith "-" && file != "-") then
    IO.eprintln usage
    return 2
  try
    let text ← if file == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile file
    match run text rows with
    | .ok result => IO.println result.compress; return 0
    | .error err =>
      IO.println (Json.mkObj [("ok", false), ("error", err)]).compress
      return 2
  catch e =>
    IO.eprintln s!"arrow-panel: {e}"
    return 2

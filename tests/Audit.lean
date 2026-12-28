import Arrow
import Lean

#print axioms Arrow.Window.collect_slice
#print axioms Arrow.Segments.validate_iff
#print axioms Arrow.Column.WellFormed.addressable
#print axioms Arrow.Column.collect_eq_logical
#print axioms Arrow.View.accepted_iff
#print axioms Arrow.View.check_slice_decode
#print axioms Arrow.null_bytes_unobservable

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if (`Arrow).isPrefixOf name && info.isTheorem then
      count := count + 1
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "{name} depends on an unexpected axiom {ax}"
  if count == 0 then throwError "Arrow theorems not found"
  logInfo m!"Checked the axiom dependencies of {count} Arrow theorem declarations."

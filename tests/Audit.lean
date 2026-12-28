import Arrow
import Lean

#print axioms Arrow.Window.collect_slice
#print axioms Arrow.Window.slice_twice
#print axioms Arrow.Bitmap.Covers.read
#print axioms Arrow.loadLE_digits
#print axioms Arrow.WordWidth.signed_range
#print axioms Arrow.WordWidth.unsigned_range
#print axioms Arrow.Segments.WellFormed.disjoint
#print axioms Arrow.Segments.validate_iff
#print axioms Arrow.Column.WellFormed.addressable
#print axioms Arrow.Column.collect_eq_logical
#print axioms Arrow.View.accepted_iff
#print axioms Arrow.View.check_slice_decode
#print axioms Arrow.null_bytes_unobservable
#print axioms Arrow.Checked.slice_nullCount
#print axioms Arrow.Chunked.slice_correct
#print axioms Arrow.Chunked.same_storage
#print axioms Arrow.Chunked.rechunk_invariant
#print axioms Arrow.Chunked.compareSlice_iff
#print axioms Arrow.Chunked.compareSlice_witness

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if !(`Arrow).isPrefixOf (privateToUserName name) then continue
    if info.isAxiom then throwError "Unexpected axiom declaration {name}"
    if info.isTheorem then
      count := count + 1
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "{name} depends on an unexpected axiom {ax}"
  if count == 0 then throwError "Arrow theorems not found"
  logInfo m!"Checked the axiom dependencies of {count} Arrow theorem declarations."

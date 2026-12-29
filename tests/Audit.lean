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
#print axioms Arrow.DictionaryIndices.validate_iff
#print axioms Arrow.DictionaryIndices.WellFormed.target
#print axioms Arrow.Column.dictionary_lookup
#print axioms Arrow.Column.null_index
#print axioms Arrow.Column.dictionary_null_iff
#print axioms Arrow.dictionary_recode
#print axioms Arrow.Checked.encodedNullCount_eq
#print axioms Arrow.Checked.nullCount_split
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
#print axioms Arrow.mem_mismatchRows
#print axioms Arrow.tail_mem_mismatchRows
#print axioms Arrow.mismatchRows_strict
#print axioms Arrow.Chunked.diffSlice_eq
#print axioms Arrow.Chunked.diffSlice_first
#print axioms Arrow.Chunked.diffSlice_zero_iff
#print axioms Arrow.Chunked.diffSlice_rows_length
#print axioms Arrow.Chunked.diffSlice_count_bounds
#print axioms Arrow.Chunked.diffSlice_rechunk
#print axioms Arrow.Chunked.changedRows_eq
#print axioms Arrow.Chunked.changedRows_empty_iff
#print axioms Arrow.Replay.read_correct
#print axioms Arrow.Replay.indices_eq
#print axioms Arrow.KernelSort.sort_eq
#print axioms Arrow.KernelSort.adaptive_eq
#print axioms Arrow.Replay.cells_physical
#print axioms Arrow.Replay.equalLocations_iff
#print axioms Arrow.Keyed.diagnose_iff
#print axioms Arrow.Keyed.Table.align_iff
#print axioms Arrow.Keyed.Table.align_sound
#print axioms Arrow.Keyed.Aligned.gather_ids
#print axioms Arrow.Keyed.Aligned.gather_values
#print axioms Arrow.Keyed.Aligned.movedCount_eq
#print axioms Arrow.Keyed.Alignment.diff_eq
#print axioms Arrow.Keyed.Aligned.pair_at
#print axioms Arrow.Keyed.Aligned.first
#print axioms Arrow.Keyed.Table.check_iff
#print axioms Arrow.Keyed.Table.certified
#print axioms Arrow.Keyed.Certified.positions
#print axioms Arrow.Keyed.Certified.decision
#print axioms Arrow.Keyed.Certified.strictly_ordered
#print axioms Arrow.Keyed.Certified.alignment
#print axioms Arrow.Keyed.Aligned.unique_gather
#print axioms Arrow.Keyed.Certified.take
#print axioms Arrow.Replay.keyed_eq
#print axioms Arrow.Replay.withTake_iff
#print axioms Arrow.Replay.uniqueTake

#print axioms Arrow.Tokens.read_correct
#print axioms Arrow.Tokens.slice
#print axioms Arrow.Tokens.token_slice
#print axioms Arrow.Tokens.request_at
#print axioms Arrow.Tokens.child_at
#print axioms Arrow.Tokens.byte_range
#print axioms Arrow.Tokens.valid_iff
#print axioms Arrow.Tokens.common_spec
#print axioms Arrow.Tokens.maximal
#print axioms Arrow.Tokens.First.index_iff
#print axioms Arrow.Tokens.describe_first
#print axioms Arrow.Tokens.certified
#print axioms Arrow.Tokens.check_iff
#print axioms Arrow.Tokens.Certified.totals
#print axioms Arrow.Tokens.Certified.counts
#print axioms Arrow.Tokens.Certified.rows
#print axioms Arrow.Tokens.Certified.witness
#print axioms Arrow.Tokens.Certified.first
#print axioms Arrow.Tokens.Certified.decision
#print axioms Arrow.Tokens.Certified.bounded
#print axioms Arrow.Tokens.replay_eq

#print axioms Arrow.Batches.Index.first_eq
#print axioms Arrow.Batches.Index.size_eq
#print axioms Arrow.Batches.Prepared.inclusion
#print axioms Arrow.Batches.Facts.changed_iff
#print axioms Arrow.Batches.Facts.distinct
#print axioms Arrow.Batches.Certified.together
#print axioms Arrow.Batches.changes_eq
#print axioms Arrow.Batches.certified
#print axioms Arrow.Batches.Certified.columns
#print axioms Arrow.Batches.Certified.witness
#print axioms Arrow.Batches.Certified.strict
#print axioms Arrow.Batches.Certified.rows
#print axioms Arrow.Batches.Certified.decision
#print axioms Arrow.Batches.Certified.outputs
#print axioms Arrow.Batches.Certified.overlap_iff
#print axioms Arrow.Batches.Certified.joint
#print axioms Arrow.Batches.check_iff
#print axioms Arrow.Batches.replay_eq
#print axioms Arrow.Batches.physical_outputs
#print axioms Arrow.Batches.physical_entry

#print axioms Arrow.Panel.exact_join
#print axioms Arrow.Panel.join_iff
#print axioms Arrow.Panel.Exact.lookup
#print axioms Arrow.Panel.Exact.permutations
#print axioms Arrow.Panel.Exact.master
#print axioms Arrow.Panel.Exact.common
#print axioms Arrow.Panel.Exact.invariant
#print axioms Arrow.Panel.event_iff
#print axioms Arrow.Panel.changed_iff
#print axioms Arrow.Panel.mixed_iff
#print axioms Arrow.Panel.opposite_iff
#print axioms Arrow.Panel.unanimous_iff
#print axioms Arrow.Panel.Exact.opposite_disagrees
#print axioms Arrow.Panel.outcome_stable
#print axioms Arrow.Panel.outcome_all
#print axioms Arrow.Panel.new_choice_iff
#print axioms Arrow.Panel.new_choice_all
#print axioms Arrow.Panel.outcome_perm
#print axioms Arrow.Panel.namedJoin_iff
#print axioms Arrow.Panel.named_permutation
#print axioms Arrow.Panel.outcome_logical
#print axioms Arrow.Panel.named_delivery
#print axioms Arrow.Delivery.rectangular_view
#print axioms Arrow.Delivery.entries_view
#print axioms Arrow.Delivery.storage
#print axioms Arrow.Delivery.rectangular_pieces
#print axioms Arrow.Delivery.coverage
#print axioms Arrow.Delivery.entries_stack
#print axioms Arrow.Delivery.Delivered.pairs
#print axioms Arrow.Delivery.invariant
#print axioms Arrow.Delivery.raw_ids
#print axioms Arrow.Delivery.Delivered.ids
#print axioms Arrow.Delivery.Delivered.rect
#print axioms Arrow.Delivery.Delivered.compatible
#print axioms Arrow.Delivery.DeliveredTracks.accepted
#print axioms Arrow.Delivery.DeliveredTracks.join_eq
#print axioms Arrow.Panel.Replay.Question.check_iff
#print axioms Arrow.Panel.Replay.aggregate_append
#print axioms Arrow.Panel.Replay.next_ordered
#print axioms Arrow.Panel.Replay.checked
#print axioms Arrow.Panel.Replay.Verified.concat
#print axioms Arrow.Panel.Replay.Question.Valid.events
#print axioms Arrow.Panel.Replay.Groups.lookup_build
#print axioms Arrow.Panel.Replay.Groups.exact_ids
#print axioms Arrow.Panel.Replay.Groups.equal_iff
#print axioms Arrow.Panel.Replay.Groups.build_append
#print axioms Arrow.Panel.Replay.Groups.combine
#print axioms Arrow.Panel.Replay.Groups.exact_changes
#print axioms Arrow.Panel.Replay.Groups.changeCount_concat
#print axioms Arrow.Panel.Replay.Question.newWrong_iff
#print axioms Arrow.Panel.Replay.wrongIds_iff
#print axioms Arrow.Panel.changed_unanimous_iff
#print axioms Arrow.Panel.Replay.Question.Valid.newWrong_iff
#print axioms Arrow.Panel.Replay.Verified.risks_iff
#print axioms Arrow.Panel.Replay.Question.Valid.wrongAgreement_iff
#print axioms Arrow.Panel.wrongAgreement_delivery
#print axioms Arrow.Panel.Replay.Rollout.alarm_iff
#print axioms Arrow.Panel.Replay.Rollout.default_iff
#print axioms Arrow.Panel.Replay.Rollout.filter_ids
#print axioms Arrow.Panel.Replay.Rollout.normalize_ids
#print axioms Arrow.Panel.Replay.Rollout.normalize_mem
#print axioms Arrow.Panel.Replay.Rollout.table_iff
#print axioms Arrow.Panel.Replay.Rollout.clean_iff
#print axioms Arrow.Panel.Replay.Rollout.optimal_iff
#print axioms Arrow.Panel.Replay.Rollout.risk_at
#print axioms Arrow.Panel.Replay.Rollout.default_ids
#print axioms Arrow.Panel.Replay.Rollout.in_reference
#print axioms Arrow.Panel.Replay.Rollout.reference_ids
#print axioms Arrow.Panel.outcome_mixed
#print axioms Arrow.Panel.same_choice_stable
#print axioms Arrow.Panel.Replay.Question.partition
#print axioms Arrow.Panel.Replay.aggregate_partition
#print axioms Arrow.Panel.Replay.Verified.partition

#print axioms Arrow.Nested.Structs.read_eq
#print axioms Arrow.Nested.Chunk.physical_eq
#print axioms Arrow.Nested.Chunk.addressable
#print axioms Arrow.Nested.Mask.addressable
#print axioms Arrow.Nested.number_at
#print axioms Arrow.Nested.number_file_stamps
#print axioms Arrow.Nested.origin_iff
#print axioms Arrow.Nested.Trace.check_replay
#print axioms Arrow.Nested.sound
#print axioms Arrow.Nested.complete
#print axioms Arrow.Nested.refused
#print axioms Arrow.Nested.Writeback.once
#print axioms Arrow.Nested.Writeback.owner_selected
#print axioms Arrow.Nested.Writeback.file_filter
#print axioms Arrow.Nested.owner_error_iff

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

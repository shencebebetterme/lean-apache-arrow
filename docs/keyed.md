# Audit a prediction table by ID

A worker may finish early and write its partition first. A correct writeback
can then change almost every row position. A different failure keeps the
prediction vector byte-for-byte and reorders only its IDs. Comparing lengths,
histograms or even the two prediction vectors misses that failure.

## Four rows to reproduce the difference

| Expected ID | Expected prediction | Candidate row | Correct writeback | Stale prediction |
| ---: | ---: | ---: | ---: | ---: |
| 1003 | 0 | 3 | 0 | 1 |
| 1001 | 1 | 2 | 1 | null |
| 1002 | null | 0 | null | 0 |
| 1004 | 1 | 1 | 1 | 1 |

The candidate ID order is `[1002, 1004, 1001, 1003]`. All four positions
move. The [correct](../examples/keyed-shuffled.json) writeback has no
differences. The [stale](../examples/keyed-stale.json) prediction vector
is identical to the expected one in storage order. Three ID/value pairs
are wrong.

```sh
lake build
.lake/build/bin/arrow-slice --by-id examples/keyed-shuffled.json
.lake/build/bin/arrow-slice --by-id --trace --diff-limit 2 examples/keyed-stale.json
# Expected exit 1. First mismatch at source row 0, candidate row 3, ID 1003.
# diff = {"actual_length":4,"expected_length":4,"mismatch_count":3,"rows":[0,1]}
```

## Compare a collection of models

[Multi-model joins](panel.md) recover both original row positions for each
model and question. A gain in one model and a loss in another can leave
the number of correct decisions unchanged.

## Check inference batches as well as predictions

An inference batch has its own integer ID, distinct from a Parquet row
group or an Arrow chunk. Add a `batch_ids` column to both keyed tables.
`--batches` checks the complete set of sample IDs sharing each request's
batch, including that request. Renaming groups or changing their internal
order preserves this set. Splitting a batch or combining parts of two
batches can change the set without changing any row count.

```sh
.lake/build/bin/arrow-slice --by-id --batches --trace examples/batches.json
python3 scripts/certify.py --batches examples/batches.json --output batch-evidence
```

Both commands exit 1. All four requests have different peers. ID 104
stays at row 3 and changes prediction from 0 to 1. Its original peer 103
is replaced by 101. `batches.first_overlap` records this witness even at
`--diff-limit 0`. The gate returns 0 only when memberships and predictions
both agree. The certificate contains the full membership witnesses, the
output diff and their exact intersection. It compares recorded data and
does not establish why the model returned a different prediction.

[Batch membership guide](batches.md) covers the six-column PyArrow API,
the measured SST-2 swap, SQL rerun plan and exact intersection proof.

## Compare generated tokens by request ID

For a List or LargeList of nonnegative int32 tokens, add `--tokens`.
The [sliced example](../examples/tokens.json) has three changed generations.
For ID 42, the first five tokens agree. The sixth changes from 15 to 16.
ID −7 loses a suffix and ID 81 gains a token after an empty generation.
The ID join rejects null, missing or duplicate IDs. Token mode additionally
rejects null sequences, null visible tokens and negative visible tokens.

```sh
.lake/build/bin/arrow-slice --by-id --tokens --trace examples/tokens.json
python3 scripts/certify.py --by-id --tokens examples/tokens.json --output generation-evidence
```

Both commands exit 1 for this comparison. The certificate includes every
request that changed and its earliest differing token. A missing token
in a strict prefix is distinct from token zero.
See the [token comparison guide](tokens.md) for the trace, Parquet workflow
and the Qwen2.5 generation example.

## Check complete partitioned files

Install the [PyArrow dependency](../requirements-pyarrow.txt) for the adapter.
The Lean executable and standalone certificate checker use no Python packages.

```sh
.venv/bin/python scripts/keyed.py expected.parquet --id sample_id --column prediction \
  --candidate part-2.parquet --candidate part-1.parquet \
  --candidate-id request_id --candidate-column label --diff-limit 5 --save comparison.json
.lake/build/bin/arrow-slice --by-id --summary comparison.json
python3 scripts/certify.py --by-id comparison.json --output evidence
```

Use `--certify evidence` on the first command for integrated checking.
The adapter reads complete IPC files, streams, Feather or Parquet columns.
The expected table has a single input file and may contain many batches.
Repeat `--candidate` to concatenate partitions in argument order. The
candidate columns default to the expected names. Each column must have one
physical Arrow type across all its partitions. Keep the files immutable
during a run. IDs and values are read from the same mapped file in two passes.

```python
from pathlib import Path
from scripts.keyed import check_files, check_keyed

report = check_files(
    Path("expected.parquet"), [Path("part-2.parquet"), Path("part-1.parquet")],
    id_column="sample_id", column="prediction",
    candidate_id="request_id", candidate_column="label", diff_limit=5,
    certificate_dir=Path("evidence"),
)
# The equivalent in-memory API accepts pyarrow.Array and pyarrow.ChunkedArray.
report = check_keyed(expected_ids, predictions, candidate_ids, labels, diff_limit=5)
```

The Python wrapper returns `ok`, `pyarrow`, `input_rows`, `candidate_rows`
and a nested native `lean` report. When requested, `certificate` contains the
complete replay record. Invalid keys return the native diagnostic without
a certificate. An incompatible PyArrow type or an I/O, oracle or proof
failure raises an exception in Python. The CLI reports those failures on stderr.

The independent check builds a Python dictionary of unique integer IDs and
uses [PyArrow take](https://arrow.apache.org/docs/python/generated/pyarrow.compute.take.html)
on both candidate columns. It verifies the recovered IDs, moved count,
mismatch count, bounded indices and first mismatch. Certification additionally
checks the **entire** list of mismatches against this reference.

## Restore the candidate's source order

The four-row example has a unique take vector `[3, 2, 0, 1]`. The first
source row is at candidate row 3. Position 1 is at candidate row 2, and
so on. Add `--take-indices` to the native `--by-id` command, or pass
`take_indices=True` to `check_files` or `check_keyed`. The resulting
`take_indices` in the Lean report is the **complete** permutation, even
when `--diff-limit` is zero. Omit this option for a bounded JSON report.

The Python CLI can instead save a private Arrow IPC file containing one
int64 column, `candidate_row`. Its row numbers address the concatenation
of the input partitions in argument order. After running the
[ONNX example](inference.md), restore every column of the worker output.

```sh
.venv/bin/python scripts/keyed.py wine-run/expected.parquet --id sample_id --column label \
  --candidate wine-run/aligned-2.parquet --candidate wine-run/aligned-0.parquet \
  --candidate wine-run/aligned-1.parquet --candidate-column prediction \
  --save-take wine-run/order.arrow
```

```python
import pyarrow as pa
import pyarrow.compute as pc
import pyarrow.parquet as pq

expected = pq.read_table("wine-run/expected.parquet")
workers = pa.concat_tables([pq.read_table(f"wine-run/aligned-{i}.parquet") for i in (2, 0, 1)])
order = pa.ipc.open_file("wine-run/order.arrow").read_all()["candidate_row"]
restored = pc.take(workers, order)
assert restored["sample_id"].equals(expected["sample_id"])
assert restored["prediction"].equals(expected["label"].cast(pa.int32()))
```

Use exactly the audited files in exactly the same order. The take only
reorders existing values. An ID-valid mismatch (exit 1) also produces a
plan for inspection and still has incorrect predictions after reordering.
Invalid IDs (exit 2) produce no plan. The IPC file must be new. The generic
proof covers the unique logical gather. Serialization and applying the
plan to external files remain outside the proof.

## Snapshot schema and result

A native `--by-id` snapshot contains exactly two tables, `expected` and
`candidate`. Each table contains `ids` and `values`. Each column uses
either `{"column": descriptor}` or `{"chunks": [descriptor, ...]}` from
the [buffer protocol](protocol.md). Arbitrary offsets, empty chunks and
independent boundaries are allowed. Select windows in the descriptors.
Nested slice plans and nested candidates are rejected.

* IDs must be non-null signed or unsigned 8/16/32/64-bit integers, unique
  within each table. The ID sets must agree exactly. The adapter also checks
  the Arrow schema of a zero-batch file. A native empty chunk list has no
  physical type to inspect.
* The value column must have one slot per ID. Null predictions are valid
  payloads in ordinary mode. Token mode rejects them. A null differs from an empty value. Top-level integers of
  different widths or signedness are compared as mathematical integers
  without a cast. A signed -1 differs from unsigned 255. Other layouts use
  [the ordinary decoded value rules](protocol.md#checking-a-candidate).
  The Python adapter additionally requires equal decoded PyArrow types for
  these other layouts. Floating point, string IDs, compound keys, repeated
  IDs, fuzzy matching and many-to-one joins are outside this profile.
* At any `--diff-limit N`, `diff` gives both complete lengths, the exact
  `mismatch_count` and up to N differing indices in increasing **expected**
  order. The default is 10. `moved_count` counts IDs at a different position,
  independent of whether their values changed. All positions are zero-based.
* A value difference adds `error.code = "row_mismatch"`, `row`, `candidate_row`,
  `expected` and `actual`. The first witness remains available at N = 0.
  Candidate positions are global across files. `--trace` reveals the first
  differing ID, values and physical prediction addresses. In `--tokens` mode
  the ID and individual token pair appear in `tokens.first`. `--summary` hides
  IDs and values even with `--trace`. Standard reports omit payloads and IDs.
* A rejected comparison has no `diff`. `column_length` reports unequal
  ID/value lengths. `null_id` gives the first null. `duplicate_id` gives
  `first_row` and `row` for the smallest repeated key on that side.
  `missing_id` identifies an expected row and `unexpected_id` a candidate
  row. A set mismatch reports the smallest key in the symmetric difference.
  Diagnostics identify a side without printing the offending ID.

Single-case exit codes are 0 for a match, 1 for a compared mismatch, and
2 for invalid input or tooling failure. Native `--jsonl` keeps the existing
per-line result contract. Native `--by-id --emit-lean` only emits proof source.
Run the certificate checker to verify it.

## What the certificate proves

All Lean names below belong to `Arrow.Keyed` unless qualified.

1. [Keys.lean](../Arrow/Keys.lean) defines `Rows.Valid` and `Compatible`.
   `diagnose_iff` proves the shape, non-null integer, uniqueness and
   key-set checks succeed exactly on compatible tables.
2. [Gather.lean](../Arrow/Gather.lean) sorts each side by numeric ID, pairs
   their entries and restores source order. `Table.align_sound` and
   `Table.align_iff` connect this computation to the original logical rows.
   `Aligned.permutation`, `gather_ids` and `gather_values` prove a one-to-one
   take in bounds. Each candidate row occurs once. Gathering the candidate
   IDs recovers the expected IDs. `movedCount_eq` counts non-fixed points.
   `Aligned.unique_gather` proves any plan recovering those IDs must be
   identical to the computed one. `Certified.take` transfers the movement
   count and every value mismatch to any such plan.
3. [Keyed.lean](../Arrow/Keyed.lean) links the bounded native scan to the
   complete verdict through `Alignment.diff_eq`. `Aligned.first` proves the
   first mismatch addresses actual entries for one shared ID, even at limit
   zero. `Certified.positions` proves that an index is reported exactly
   when the expected ID/value pair at that position is absent from the
   entire candidate. `Certified.strictly_ordered` excludes repeated indices.
   `Certified.decision` equates an empty mismatch list with permutation of
   the complete ID/value pairs.
4. [Replay.lean](../Arrow/Replay.lean) checks the physical bytes of each
   chunk against a concrete list independently in the kernel. `cells_physical`
   composes these local proofs. The final join proof covers **all chunks
   together**, including duplicate IDs across partition boundaries.
   [KernelSort.lean](../Arrow/KernelSort.lean) proves its structurally recursive
   evaluator and already-ordered shortcut equal to the library merge sort.
   `Replay.keyed_eq` links replay to the same check used in the native library.

`--certify DIR` creates a new private directory after replay with `snapshot.json`,
`Proof.lean` and `report.json`. The report includes `matches`, `moved_count`,
the full `diff` (all indices regardless of `--diff-limit`), SHA-256 digests of
the snapshot and proof, seven `ArrowKeyedCase` theorem roots and the checked
declaration count. Token mode adds eight more roots. Lean, leanchecker and Nanoda check the proof. Both a
match and a mismatch are certifiable. A mismatch proves the absence of
a permutation preserving every ID/value pair.

```sh
python3 scripts/certify.py --by-id evidence/snapshot.json --output replay
```

The proof begins at literal bytes. It does not establish which model or
file produced them, nor the correctness of input parsing, diagnostic
serialization or the model. Use stable IDs assigned before sharding and
an independently trusted reference. The tool cannot detect an error shared
by both tables. **Snapshots and proof sources contain all bytes**, including
hidden, masked and out-of-window content. `--summary` does not redact files.

Native alignment sorts lists, then performs a linear comparison. The adapter
also materializes complete Arrow columns, a snapshot, an independent hash
join and gathered arrays. A bounded report does not bound memory. The
adapter uses Parquet batches of 128 rows during ordinary certification,
16 rows during token certification and 65,536 otherwise. Override with `--batch-size`. IPC and in-memory arrays retain
their original chunks. Large concrete proofs can exhaust memory. Use
the native comparison on large files and replay bounded cases as needed.

## Replay shuffled source and candidate orders

When the expected IDs are themselves out of order, the join needs two ID
sorts and a final sort back to source order. The emitter checks each ID
sort in a separate theorem before evaluating the final join. The sorted
records retain their ID, value and original position. A forged position
invalidates its local proof. This keeps the physical read and sort work
in separate kernel evaluations. A single global comparison still enforces
the ID contract across all partitions.

```sh
.venv/bin/python tests/keyed_replay.py --rows 3080 --output shuffled-run
python3 scripts/certify.py --by-id shuffled-run/evidence/snapshot.json --output shuffled-run/replay
```

The [regression](../tests/keyed_replay.py) generates two files of signed
int64 IDs in independent orders with an identical int32 prediction vector.
On Python 3.13 the fixed seed moves 3,078 IDs and changes 3,035 ID/value
pairs. The first command succeeds when the proof recovers the complete
expected result. Replaying the verified mismatch returns exit 1. CI uses
129 rows to exercise both physical chunk and sort-proof boundaries. Concrete
replay is substantially more expensive than a native audit. Resource usage
depends on payload size, ordering, source chunking and the number of changes.

For a resource check on Linux, run the standalone certificate command in a
subshell with `ulimit -v 8388608` and `LEAN_NUM_THREADS=4`. A local run on
this 3,080-row case completed with a peak single-process RSS of 4,885,944
KiB measured by GNU time. The limit is on virtual address space per process.
The measurement is specific to that run and does not bound other cases.

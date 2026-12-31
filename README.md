# Lean Apache Arrow

Trace Arrow values from zero-copy slices through filtering, batching and writeback to their original rows.

[中文说明](README.zh-CN.md) · [Check an IPC writeback](docs/nested.md#capture-your-own-writeback) · [Audit predictions by ID](docs/keyed.md) · [Hexagon paper](https://hexagonmath.org/2612.12392v1) · [BibTeX](#citation) · [LeanFactory](https://github.com/shencebebetterme/LeanFactory)

> **All eight child values matched byte for byte. Row 3 received all four children of row 16.**

When a pipeline filters and flattens Arrow lists in batches, verify which input row owns each output. Lean Apache Arrow checks the parent and slot alongside the value, so you can catch a misplaced write before publishing an IPC file.

Replay both PyArrow recordings from the repository root with [Lean 4.35.0](lean-toolchain) and Python 3.10+. The offline check needs only the Python standard library.

```sh
lake build
python3 -S scripts/nested.py examples/nested-safe.json

# Counterexample, expected exit 1
python3 -S scripts/nested.py examples/nested-local.json
```

## Eight correct children, four written to the wrong row

The second report gives `error: "child_owner"` with `ownerErrors: [4, 5, 6, 7]` and `payloadErrors: []`. At position 4, `firstOwner` expected `[16, 5, 1, 0]` and found `[3, 1, 1, 0]`. These are the file row, row group, row within the group and slot in the list, all zero-based.

| Recording | Filtered file rows | Children | Wrong owners | Exit |
|---|---|---:|---:|---:|
| [Gather within each batch](examples/nested-safe.json) | 3, 9, 10, 16 | 8 | 0 | 0 |
| [Use local indices on the full table](examples/nested-local.json) | 3, 9, 10, 16 | 8 | **4** | 1 |
| [Filter for midnight](examples/nested-alt.json) | 12, 15 | 5 | 0 | 0 |

**Gather IDs from the same batch as the lists.** In the [capture code](scripts/capture_nested.py#L150), `list_parent_indices` returns four zeros for the batch starting at row 16. Passing those zeros to `take` on the whole filtered table selects row 3 four times. Rows 9 and 10 hold a null list and an empty list, so neither adds any children.

### Save and replay the writeback proof

```sh
work=$(mktemp -d)
python3 -S scripts/nested.py examples/nested-safe.json --write "$work/Safe.lean"
python3 -S scripts/nested.py examples/nested-safe.json --verify "$work/Safe.lean"
# Both commands below return 1 for the recorded ownership error.
python3 -S scripts/nested.py examples/nested-local.json --write "$work/Rejected.lean"
python3 -S scripts/nested.py examples/nested-local.json --verify "$work/Rejected.lean"
```

[The checker](scripts/nested.py) reads sliced `List<Struct<v: Int16>>` buffers across seven row groups, six list chunks and four mask chunks. It distinguishes null lists from empty lists and null structs from structs with a null field.

The [Lean model](Arrow/Nested.lean) checks the mask, filtered rows and child tags separately. [Nested.sound](Arrow/Nested.lean#L132) recovers the ordered output and every child’s source. [Writeback.once](Arrow/Nested.lean#L199) rules out duplicate writes.

Exit **0** means the kernel verified that the recording meets this contract. Exit **1** means it verified a violation. Exit **2** signals malformed input, I/O, a certificate mismatch or a replay error. Verification compares the supplied bytes and compiles only regenerated source.

[Check your own IPC files or repeat the capture](docs/nested.md) with PyArrow 27.0.0. The demo rebuilds the [Lean Parquet](https://github.com/shencebebetterme/lean-parquet) 21-row file and adds a nested column in memory. File decoding, timestamp alignment, exported buffers and tags are trusted. Keep snapshots and proofs private because they include masked and out-of-view bytes.

## Did every prediction stay with its ID?

[Generated tokens](docs/tokens.md) · [Batch membership](docs/batches.md) · [Multi-model joins](docs/panel.md)

The [valid example](examples/keyed-shuffled.json) moves all four samples
and preserves their predictions. In the [broken example](examples/keyed-stale.json)
the prediction vector stays byte-for-byte identical. Three samples receive
the wrong value because only the IDs moved.

```sh
lake build
.lake/build/bin/arrow-slice --by-id examples/keyed-shuffled.json
.lake/build/bin/arrow-slice --by-id --trace examples/keyed-stale.json
# Expected exit 1. Changed rows [0, 1, 2]. Source row 0 and candidate row 3 share ID 1003.
```

Verify the ordinary by-ID proof with the pinned Lean toolchain and Python 3.10+
standard library. This checks the exact JSON bytes, every typed buffer, all
changed rows and the unique candidate order `[3, 2, 0, 1]`.

```sh
work=$(mktemp -d)
python3 scripts/verify_keyed.py --emit examples/keyed-shuffled.json "$work/Proof.lean"
python3 scripts/verify_keyed.py examples/keyed-shuffled.json "$work/Proof.lean"
```

Use a new proof path. Exit 0 means the rows match, 1 proves a difference,
and 2 reports an invalid input or replay failure. Appending a newline to the
JSON gives `certificate mismatch`. [Verification](scripts/verify_keyed.py)
checks the supplied bytes and sends only regenerated source to Lean.
Keep proof files private because they contain hidden and masked bytes.

The [partitioned file adapter](docs/keyed.md) checks every ID and value
against PyArrow.take. Reject duplicate, null, extra or missing IDs before
comparing predictions. Use `--certify DIR` for a replayable proof of the
exact assignment across all partitions, including every changed row.
[Export the unique take vector](docs/keyed.md#restore-the-candidates-source-order)
with `--save-take order.arrow` to restore a worker table in PyArrow.

### A local optimization fix can introduce a shared mistake

On ARC-Challenge question 746, Qwen2.5 answers B correctly with the
default ONNX Runtime optimizations. Disabling two fusions restores its
original D. The other three models already choose D. A service that
skips human review on unanimous answers now accepts a mistake.

[Replay the nine measured columns](examples/ort/README.md) without
weights. The Qwen change removes 20 new unanimous errors, leaves 3
and introduces 8 others. Lean verifies the exact IDs for all 16
model configurations and proves which plans require the fewest
model changes to remove every new shared error on this evaluation.

```sh
lake build
python3 -m venv .venv
.venv/bin/python -m pip install --only-binary=:all: -r requirements-duckdb.txt
.venv/bin/python scripts/ort_panel.py --require-stable joint --certify --output arc-run
```

### One model gains a correct answer while another loses it

On [ARC-Challenge row 11](docs/arc.md), the correct answer is A. In two
captured INT8 runs, Qwen2.5 changes from A to D and Qwen3 from D to A.
Each path has one correct answer, from a different model.

Across 3,548 questions, the models change in opposite directions on
**222**. They move together to a new unanimous choice on 99. Joining by
split-local row alone would create 5,892 pairs. The [DuckDB and Arrow
audit](docs/arc.md#replay-without-weights) checks every model and file
position against Lean and can independently replay every aligned choice.

[Add Helium](docs/arc.md#two-identical-vote-changes-with-opposite-effects)
and exactly two questions switch between unanimous choices. On both,
all three models move from A to B. One question loses three correct
answers. The other gains three. Lean certifies the exact question IDs
for every combination of changes across models.

```sh
lake build
.lake/build/bin/arrow-panel --rows examples/arc-agreement.json
lake env lean -DwarningAsError=true examples/ArcAgreement.lean
# IDs 232 and 1836. Every model keeps one correct answer and changes both choices.
```

The [two-row proof](examples/ArcAgreement.lean) starts at sliced Arrow
buffers and recovers all twelve worker positions. The answer labels
come from the measured runs. The worker order is simulated.

[Add Granite](docs/arc.md#when-four-models-agree-on-a-wrong-answer)
as a fourth model and it keeps all 3,548 of its choices. Yet 82
questions change from disagreement to unanimity. On **23** of those
the four models converge on the same wrong answer. The packed evidence
and twelve original Parquet exports give the same Lean proof for the
comparison they share. An [optional release check](docs/arc.md#reject-new-unanimous-errors)
rejects the new shared errors and certifies their exact IDs.

A [two-row swap](docs/arc-drift.md) preserves every question ID in every
transition group. `--against PRIOR/questions.parquet` still finds the two
wrong assignments, even when models and worker batches change order.
Add `--certify` to prove their exact count and identify every changed
question and model slot.

Use [the Python adapter](docs/panel.md#pyarrow) for your own integer
decision columns. It accepts independently ordered, sliced and chunked
tables with one answer per ID.

### A prediction changes even though its row stays put

[In a DistilBERT SST-2 run](docs/batches.md), ID 527 stays in batch 65,
slot 7. Swapping two **other** inputs changes that sample's prediction
from negative to positive. Its batch lost ID 520 and gained ID 0. Both
calls still have eight inputs.

| 872 measured requests | Rows moved | Changed member sets | Changed quantized score pairs | Different class |
| --- | ---: | ---: | ---: | ---: |
| Swap 0 and 520 | 2 | 16 | 16 | 1 |
| Sort the returned rows by ID | 0 | 16 | 16 | 1 |
| Restore groups and run each batch in reverse slot order | 872 | 0 | 0 | 0 |

The [offline replay](scripts/distilbert_batches.py) uses the two complete
affected batches and separately observed scores for the reversed schedule.
The [DuckDB join](scripts/distilbert_plan.sql) restores membership before a
rerun. The proof checks both the membership of each request and its
observed output. The FP32 control keeps all score bits even when peers change.

```sh
lake build
python3 -m venv .venv
.venv/bin/python -m pip install --only-binary=:all: -r requirements-duckdb.txt
.venv/bin/python scripts/distilbert_batches.py --certify-scores --output sst-run
.venv/bin/python scripts/batches.py sst-run/reference.parquet --candidate sst-run/swapped.parquet \
  --id sample_id --batch-id batch_id --column prediction --trace --diff-limit 1
# Exit 1. lean.batches.first_overlap identifies ID 527 despite the one-row display limit.
```

[Replay all 872 rows](docs/batches.md#replay-all-872-samples) or supply
your own partitioned outputs. Use a batch ID that identifies a complete
inference call within its run. Batch names may differ between runs.

### Which generated token changed first?

In a [Qwen2.5 greedy generation run](docs/tokens.md#measured-qwen25-generation-exports),
both worker exports reversed all 128 requests. The negative control changed
128 sequences. The repaired export preserved all 1,760 reference tokens.
For the France-capital request, ID 0 moved to candidate row 127. The first
five tokens agreed, then token 12095 became 279.

```sh
lake build
.lake/build/bin/arrow-slice --by-id --tokens --trace examples/tokens.json
# Exit 1. This smaller fixture covers a substitution and both strict-prefix cases.
```

[Replay an offline Parquet demo](docs/tokens.md) with Lean, PyArrow and
DuckDB, or point the gate at your own generated `List<int32>` column.
`--certify` checks the complete list of earliest divergences and both
token totals, including empty sequences and missing suffixes.
The [100,000-request stress test](docs/tokens.md#a-large-writeback-with-identical-totals)
finds **101 changed sequences** despite identical totals of 1,599,925 tokens.

### An ONNX writeback with identical class counts

[Train and run a CPU classifier](docs/inference.md) on the public UCI Wine
dataset. Both outputs cover the same 130 held-out IDs, with class counts
38, 55 and 37. In each output 128 samples moved.

| Three Parquet partitions | Differences by position | Differences by ID |
| --- | ---: | ---: |
| Correct worker output | 90 | **0** |
| Shuffled IDs with the original sequence of labels | 0 | **90** |

```sh
lake build
python3 -m venv .venv
.venv/bin/python -m pip install --only-binary=:all: -r requirements-inference.txt
.venv/bin/python scripts/inference_demo.py --certify --output wine-run
.venv/bin/python scripts/keyed_scale.py --rows 1000000 --partitions 8
```

The [ONNX run](examples/wine-writeback.json) checks both writebacks in Lean and
Nanoda, reopens the original Parquet files in order and checks each saved IPC
take vector. See [file verification](docs/inference.md#inspect-one-failure).
The file digests bind the inputs. Decoding, model execution and the assignment
of stable IDs are trusted. Use [Lean Parquet](https://github.com/shencebebetterme/lean-parquet)
to audit which row groups contributed to a query result.

A separate million-row synthetic Parquet test moves 999,992 IDs. Lean's executable,
PyArrow and DuckDB agree on all 100 injected changes. The concrete proofs
start at the Arrow buffers. The larger stress test runs without a certificate.

## A slice crossing a bitmap byte

[Buffer protocol](docs/protocol.md) · [Proof guide](docs/proofs.md) · [Replay a proof](https://github.com/shencebebetterme/LeanFactory/blob/main/PROJECTS.md#lean-apache-arrow)

**Check a zero-copy slice down to its bitmap bit and byte range.** A column
adapter can return the right number of rows while quietly turning a null into an
empty string. Lean Arrow gives engineers a reference reader for raw buffers and
a theorem explaining when a metadata-only slice preserves the logical values.

![Validity crosses a byte boundary. Physical slot 8 is null over two hidden bytes. Slot 9 is valid and empty.](docs/validity-boundary.svg)

## Reproduce the boundary case

With [Elan](https://github.com/leanprover/elan) on your path, run from this directory.
The pinned Lean 4.35.0 toolchain contains all Lean dependencies.

```sh
lake exe arrow-slice --trace examples/binary.json
```

The view starts at slot 5. Slicing first by `[1, 5]` and then by `[1, 3]` selects
three rows across a bitmap byte boundary. The two validity bytes are `ff 06`.

| Physical slot | Validity byte, bit | Byte range | Result |
| ---: | ---: | --- | --- |
| 7 | 0, 7 | [2, 3) | `"41"` is one byte, ASCII A |
| 8 | 1, 0 | [3, 5) | `null` hides **two bytes** |
| 9 | 1, 1 | [5, 5) | `""` is valid and empty |

Reading the first three bits of the original bitmap would mark all three rows
valid. Treating repeated offsets as null would discard the last row. The reader
computes validity and length separately.

**Try a failing producer.** [This snapshot](examples/wrong-mask.json) includes
an independently encoded candidate with the right length and a deliberately
incorrect validity mask. The checker finds the first mismatch at result row
1. The source row at physical index 8 is null. The candidate row at index 1
is a valid empty value. The [witness theorem](Arrow/Compare.lean) also proves
that every earlier row matches.

```sh
lake exe arrow-slice --trace examples/wrong-mask.json
# expected exit 1 with row_mismatch, expected.value = null, actual.value = ""
```

Change only the candidate validity byte from `07` to `05` in the [matching snapshot](examples/matching-mask.json). The compact representation omits the two hidden bytes under null. All three logical values still match.

```sh
lake exe arrow-slice --trace examples/matching-mask.json
```

More fixtures cover aggregate queries, nested children, cross-batch selection
and incorrectly ordered offsets.

```sh
lake exe arrow-slice --summary examples/binary.json
# {"length":3,"null_count":1,"offset":7,"ok":true}

lake exe arrow-slice examples/nested.json
# {"length":4,"null_count":1,"offset":0,"ok":true,"values":[[7,null],[],null,[-2,256]]}

lake exe arrow-slice examples/chunks.json
# {"chunks":[[3,1],[0,0],[0,3],[0,0]],"length":4,"null_count":1,"offset":2,"ok":true,"values":[12,20,null,22]}

lake exe arrow-slice examples/descending.json
# exits 1, descending_offsets at offset[1] > offset[2], even though slot 1 is null
```

In the chunked example, the last row of one batch and three rows from another
form the answer. The zero-length entry in between does not shift any logical
index. Each output pair records the physical offset and length for one original
chunk, including empty chunks.

## Count every changed row

An adapter swaps two rows and appends a null in [this example](examples/reordered.json).
The source slice is `[12, 20, null, 22]`. The candidate is `[12, null, 20, 22, null]`.
Their differing positions are 1, 2 and 4. A missing row differs from a present null.

```sh
lake exe arrow-slice --summary --diff-limit 2 examples/reordered.json
# expected exit 1, error.row = 1
# diff = {"actual_length":5,"expected_length":4,"mismatch_count":3,"rows":[1,2]}
```

`--diff-limit N` counts **all** differences and lists the first N zero-based
positions within the result. Use `--diff-limit 0` for an empty index list.
The first witness remains available at any limit. A match has count zero.
The [proof](Arrow/Diff.lean) covers both lengths, the exact count and index
prefix, and equality with the default first witness under independent chunking.

## Check a real file

The optional adapter accepts IPC files and streams, Feather, and Parquet.
It compares Lean's output with PyArrow and checks native buffer addresses
after each slice. Use it in a data pipeline regression test, during a reader
migration, or to isolate a failing batch.

```sh
lake build
python3 -m venv .venv
.venv/bin/python -m pip install --only-binary=:all: -r requirements-pyarrow.txt
.venv/bin/python scripts/make_demo.py demo.arrow --correct correct.parquet --wrong-mask wrong-mask.parquet
.venv/bin/python scripts/audit.py demo.arrow --column event --slice 6:5 --slice 1:3 --trace
.venv/bin/python scripts/audit.py demo.arrow --batch 1 --column tokens --summary
.venv/bin/python scripts/audit.py demo.arrow --all-batches --column event --slice 9:5 --trace
```

### Compare a pipeline's output with its input

Pass the result of your own reader or conversion job to `--candidate`.
The checker compares the entire candidate column to the requested source slice.
The demo creates two Parquet files, each with two row groups. Both have the
same three rows by count. Only one preserves the null.

```sh
.venv/bin/python scripts/audit.py demo.arrow --column event --slice 7:3 --candidate correct.parquet
# exit 0 with matches = true
.venv/bin/python scripts/audit.py demo.arrow --column event --slice 7:3 --candidate wrong-mask.parquet --trace
# expected exit 1 at row 1
```

By default the adapter selects the first source record batch. Use `--all-batches`
on bounded files to check a global slice across the entire source column.
Candidate mode always compares row values. It permits different chunk boundaries,
offsets, and hidden data under nulls.

For a regression gate, count all changes and bound the diagnostic output.
`--summary` suppresses values even when the first row has a long nested payload.

```sh
.venv/bin/python scripts/audit.py demo.arrow --all-batches --column event --slice 7:3 \
  --candidate wrong-mask.parquet --summary --diff-limit 5
# expected exit 1, lean.diff.mismatch_count = 1, lean.diff.rows = [1]
```

In Python, compare a reference label column with predictions in the same order
and decoded Arrow type. Both inputs can be arrays or chunked arrays.

```python
import pyarrow as pa
from scripts.audit import check_candidate

labels = pa.chunked_array([[12, 20], [None, 22]], type=pa.int16())
predictions = pa.array([12, None, 20, 22, None], type=pa.int16())
report = check_candidate(labels, [], predictions, summary=True, diff_limit=2)
assert report["lean"]["diff"] == {
    "expected_length": 4, "actual_length": 5, "mismatch_count": 3, "rows": [1, 2]
}
```

Use `--save case.json` to save a reproducer for `arrow-slice`.
**Snapshots contain complete raw buffers, including masked bytes and rows outside
the slice.** Keep them private. The JSON transport copies bytes. Only the slice
operation inside the model changes metadata alone.

## Keep a proof of a comparison

For a bounded regression case, save a comparison with `scripts/audit.py --save case.json`.
The [certificate tool](scripts/certify.py) takes a snapshot and runs Lean,
`leanchecker` and Nanoda. It also works on the small fixtures without PyArrow.

```sh
lake build
python3 scripts/certify.py examples/dictionary-recode.json --output matching
# Expected exit 1 with a proof that precisely positions 2 and 3 differ
python3 scripts/certify.py examples/dictionary-stale.json --output changed
lake env lean changed/Proof.lean
```

The generated theorem `ArrowCase.positions` characterizes the differing positions
for **every** index. `ArrowCase.decision` proves whether all logical values agree.
Both certificates start from literal column buffers and validate the views
again. A replay failure exits 2. **Treat the certificate as raw data.** It includes
masked bytes and rows outside the slice. Use a new private output directory.
[Protocol and trust boundary](docs/protocol.md#comparison-certificates).

## When a category code changes meaning

Two Arrow batches both store keys `[0, 1]`. The first dictionary is `[A, B]`
and the second is `[B, A]`. The logical rows are `[A, B, B, A]`. A converter
that keeps the keys and reuses the first dictionary changes two rows.
The [recoding theorem](docs/proofs.md#dictionary-encoded-arrays) covers key
remapping, including merging duplicate entries.

```sh
lake exe arrow-slice --diff-limit 2 examples/dictionary-recode.json
# matches after remapping to [0, 1, 1, 0] and widening the keys
lake exe arrow-slice --diff-limit 2 --trace examples/dictionary-stale.json
# expected exit 1, diff.rows = [2, 3]
lake exe arrow-slice --trace examples/dictionary.json
# one null index plus one valid key pointing at null
# null_count = 1, decoded_null_count = 2
```

[Replay a real PyArrow IPC stream](scripts/dictionary_demo.py) with a dictionary
replacement between batches. The demo generates synthetic labels and checks
an eight-row slice against three outputs. Remapped keys and a plain Parquet
column both match. A stale dictionary changes rows 4, 5 and 6.

```sh
.venv/bin/python scripts/dictionary_demo.py --output dictionary-case
.venv/bin/python scripts/audit.py dictionary-case/labels.stream --column label \
  --all-batches --slice 1:8 --candidate dictionary-case/stale.stream --summary --diff-limit 2
# expected exit 1, lean.diff.mismatch_count = 3, lean.diff.rows = [4, 5]
```

The [dictionary profile](docs/protocol.md#dictionary-columns) accepts unordered
top-level dictionaries with signed 8/16/32/64-bit keys and Binary, LargeBinary
or corresponding UTF-8 string values.

## SQL case study · same row count, different answers

[Run four DuckDB queries](scripts/duckdb_demo.py) on an Arrow table split at
row 8. Each orders by a unique row identifier, selects three rows beginning
at row 7, and writes its output to Parquet. The first query preserves every
column. The other three deliberately use [COALESCE](https://duckdb.org/docs/current/sql/functions/utility)
to replace one column's nulls. Lean reports the first changed result row using
zero-based indexing.

| SQL projection | event | tokens | ready |
| --- | --- | --- | --- |
| Plain slice | match | match | match |
| Null string becomes `''` | **row 1** | match | match |
| Null list becomes `[]` | match | **row 2** | match |
| Null Boolean becomes `false` | match | match | **row 0** |

```sh
.venv/bin/python -m pip install --only-binary=:all: -r requirements-duckdb.txt
.venv/bin/python scripts/duckdb_demo.py
```

This is an integration test of the comparison workflow. DuckDB executes each
requested projection correctly. A pipeline that promises to preserve a slice
would break that promise by inserting any of those defaults.

## What is established

| Evidence | Result |
| --- | --- |
| [Layout checker](Arrow/Segments.lean) | A linear adjacency scan is equivalent to requiring every visible offset pair to be ordered, in range and nonnegative, with sufficient buffer coverage. |
| [End-to-end theorem](Arrow/View.lean) | Once a view passes, every chain of slices keeps the same column, has in-bounds recursive accesses, and decodes to logical `drop` and `take`. |
| [Cross-batch slicing](Arrow/Chunked.lean) | A global slice over separate buffers gives the same rows and decoded null count after any change of chunk boundaries that preserves the input rows. |
| [Producer comparison](Arrow/Compare.lean) | A match is equivalent to equality of all logical rows. A mismatch identifies the earliest difference, distinguishing a missing row from a present null. |
| [Bounded diff](Arrow/Diff.lean) | The scan counts all unequal positions. It lists exactly the first N or all of them if fewer. Repartitioning either input preserves the report. |
| [ID alignment](Arrow/Gather.lean) | Every accepted table yields a permutation of candidate positions. Gathering by those positions recovers every source ID. |
| [Prediction identity](Arrow/Keyed.lean) | Zero changed positions is equivalent to permutation of the complete ID/value pairs. Every reported position identifies a lost pair. |
| [Batch membership](Arrow/Batches.lean) | Each affected request appears exactly once. A lost or gained peer is an actual sample in the difference of the member sets. |
| [Joint changes](Arrow/BatchOutputs.lean) | The same ID and both row positions recover the outputs. The overlap contains exactly samples with both context and output changes. |
| [Token sequences](Arrow/Tokens.lean) | Every changed sequence has one unique earliest differing index, including either strict-prefix case. |
| [Missing data](Arrow/View.lean) | Replacing the bytes of a null binary slot alone cannot change the output of any slice. |
| [Summary query](Arrow/NullCount.lean) | Encoded nulls come from the parent bitmap. Decoded nulls additionally count valid keys to null entries. Lean uses no value payloads for these counts. |
| [Dictionary lookup](Arrow/Dictionary.lean) | Every valid key is nonnegative and in range. A masked key never needs a dictionary target. |
| [Dictionary tests](tests/dictionary_diff.py) | 3,872 slice cases and 4,832 native steps across 16 key/value type pairs, plus 64 remapping, decoding and stale-dictionary comparisons. |
| [Native differential tests](tests/pyarrow_diff.py) | PyArrow 27.0.0 matched on 3,312 Array and 1,746 ChunkedArray cases across 20 types, 31,056 output rows, 7,002 slice steps, 572 first-witness comparisons, 132 full diffs and 36 file/batch/column checks. A separate 4,097-row IPC-to-Parquet test verifies the count after renaming and rebatching. |

Supported layouts are Boolean, signed and unsigned 8/16/32/64-bit integers,
Binary, LargeBinary, List, LargeList and signed dictionary lookup in Lean.
The adapter treats strings as UTF-8 bytes. See the [scope and specification
mapping](docs/proofs.md) for precise assumptions. The claims cover immutable,
little-endian Lean buffer snapshots. Native lifetimes, parser correctness,
the PyArrow implementation and a full Arrow conformance audit are outside the proofs.

## Verify locally

```sh
scripts/check.sh             # build, examples, axiom audit, kernel replay, CLI regressions
scripts/check.sh --pyarrow   # also compare with PyArrow after the optional install above
python3 scripts/replay.py    # replay exported theorem roots independently with Nanoda
```

The default checks need Bash, Elan and Python 3 with its standard library.
The optional suite is exercised on Linux x86-64 with Python 3.13.
Read [the proof guide](docs/proofs.md) to reuse the library in Lean.

## Citation

Ce Shen. [Exact Timestamp Pruning and Nested Row Provenance with lean-parquet and lean-apache-arrow](https://hexagonmath.org/2612.12392v1). Hexagon, 2026.

[PDF](https://hexagonmath.org/pdf/2612.12392v1) · [Download BibTeX](https://hexagonmath.org/api/bibtex/2612.12392v1)

```bibtex
@misc{hexagon:2612.12392v1,
  title={{Exact Timestamp Pruning and Nested Row Provenance
          with lean-parquet and lean-apache-arrow}},
  author={{Ce Shen}},
  key={hexagon:2612.12392v1},
  howpublished={Hexagon preprint hexagon:2612.12392v1},
  year={2026},
  note={Contributor credit: Ce Shen. Text origin: Primarily AI-generated.
        All parts of this contribution have been checked and understood by a human.
        Declared AI tools: OpenAI generative AI tool (AI)},
  url={https://hexagonmath.org/2612.12392v1}
}
```

# Proof guide

The model follows the regular layouts in [Arrow Columnar Format 1.5](https://arrow.apache.org/docs/format/Columnar.html)
and the nonzero array offsets of the [C Data Interface](https://arrow.apache.org/docs/format/CDataInterface.html#c.ArrowArray.offset).
The peer implementation in the tests is [PyArrow Array.slice](https://arrow.apache.org/docs/python/generated/pyarrow.Array.html#pyarrow.Array.slice).
All theorem names below are in namespace `Arrow`.

## The checked API

```lean
import Arrow
open Arrow

example (v : View) (checked : Checked) (ok : v.check = .ok checked) (plan : Plan) :
    (checked.slice plan).decode = plan.logical (v.column.logical v.window) :=
  (View.check_slice_decode ok plan).2.2
```

A [View](../Arrow/View.lean) pairs a physical column with a window. A
successful `View.check` returns a `Checked` view carrying its layout proof.
For a plan of relative requests, `Checked.slice` folds over metadata alone.
Each step computes

```text
new_offset = offset + min(start, length)
new_length = min(count, length - start)    // subtraction saturates at zero
```

The result retains the original column by construction. This is a value-level
statement. Actual pointer sharing is checked separately on PyArrow by comparing
buffer addresses and sizes before and after each native slice.

`Checked.decode` gathers only the selected rows. `Column.logical` describes
a separate reference evaluation using sublists of a fully materialized binary
buffer or child column. Boolean and integer leaves share their scalar decoders
in these two paths. `Plan.logical` repeatedly drops and takes logical rows.
`View.check_slice_decode` proves that both paths agree, that the storage
description is unchanged and that all selected recursive addresses are in bounds.

## Chunked columns

[Chunked](../Arrow/Chunked.lean) fuses a plan on the concatenated row count,
then computes a relative window per record batch. The actual payloads remain
separate. The key law distributes `drop` and `take` over concatenation. For
a first chunk of length `n` the remainder starts at `start - n` and requests
`count - (n - start)` rows, using saturating natural subtraction.

`Chunked.slice_correct` and `Chunked.slice_nullCount` prove agreement with
logical concatenation, including decoded nulls, empty chunks and requests beyond the end.
`Chunked.same_storage` retains every original column in order.
`Chunked.rechunk_invariant` states that a rewrite preserving the input logical
rows also preserves every sliced output and its decoded null count.
[PyArrow ChunkedArray.slice](https://arrow.apache.org/docs/python/generated/pyarrow.ChunkedArray.html#pyarrow.ChunkedArray.slice)
can omit empty descriptors. Differential tests compare the nonempty native
chunk addresses and reconstruct the original chunk numbering for the trace.

## Dictionary-encoded arrays

The [Arrow dictionary layout](https://arrow.apache.org/docs/format/Columnar.html#dictionary-encoded-layout)
stores integer keys and their validity in the parent. The dictionary has its own
buffers, length, offset and validity, also visible through the
[C Data Interface](https://arrow.apache.org/docs/format/CDataInterface.html#dictionary-encoded-arrays).
Entries may repeat or be null.

[DictionaryIndices.validate_iff](../Arrow/Dictionary.lean) relates a linear
scan to three conditions on the declared parent window. The bitmap must
cover it, all signed index words must fit in the data buffer, and each valid
index must be nonnegative and strictly below the dictionary length.
`DictionaryIndices.WellFormed.target` places the physical target inside the
dictionary window after adding its own offset. A masked key has no target.
The index word still requires storage. The checker validates the entire
declared dictionary, including entries never selected.

[Column.dictionary_lookup](../Arrow/Column.lean) proves that indexing the
materialized dictionary returns exactly the physical reader's value. Thus
the fallback for a missing list entry is unreachable for a valid key.
`Column.null_index` handles the other case. They fit into the existing
`Column.collect_eq_logical` and `View.check_slice_decode` contracts.
`Chunked.slice_correct` handles different dictionaries per chunk and
`Chunked.same_storage` preserves both index and dictionary buffers in the model.

The [dictionary_recode theorem](../Arrow/View.lean) gives a sufficient
condition for rewriting a dictionary at any index width. For equal-length
views with equal index validity, choose a map `f` from old keys to new keys.
Every valid key `k` must become `f(k)`, and looking up `f(k)` in the new
dictionary must recover the old value for every old dictionary position.
Then every subsequent slice plan decodes identically. The map can merge
duplicates. Direct candidate comparison also accepts other rewrites such as
replacing a valid reference to null by a null index.

[Checked.nullCount_split](../Arrow/NullCount.lean) proves that the decoded
null count equals the parent bitmap's null count plus the number of valid
indices whose decoded entries are null. The parent count is the Arrow
`null_count` field. For ordinary columns both counts coincide.
The theorem `Column.row_isNull` uses `decodedValid` to distinguish the cases.

The [dictionary tests](../tests/dictionary_diff.py) compare the executable
against [native dictionary decoding](https://arrow.apache.org/docs/python/generated/pyarrow.DictionaryArray.html#pyarrow.DictionaryArray.dictionary_decode)
and a separate Python lookup, and include dictionary buffer addresses in native
slice checks. The [IPC stream demo](../scripts/dictionary_demo.py) exercises
replacement between batches. PyArrow handles IPC messages and compression.
The proofs start at the resulting array buffers.

## Checking an independent output

[Compare](../Arrow/Compare.lean) implements a recursive equality test for cells
and a first-difference scan over decoded rows. `Chunked.compareSlice_iff`
establishes that returning no difference is equivalent to exact equality
between the selected logical source rows and the candidate's logical column.
`Chunked.compareSlice_witness` proves that a reported index yields the two
stated, unequal rows and that the logical prefixes of that length agree.
A missing row is `none`. A present null is `some .null`. Repartitioning,
padding and bytes under a null can change without changing any logical row.

The CLI separately checks compatible layouts when both inputs have at least
one descriptor. The file adapter also requires matching decoded Arrow types. These
transport checks and the presentation of trace addresses are tested. The
witness theorem concerns the row index, logical values and earlier prefixes.

The [SQL demo](../scripts/duckdb_demo.py) runs the comparison on an
[Arrow table scanned by DuckDB](https://duckdb.org/docs/current/guides/python/sql_on_arrow).
An explicit unique key fixes row order before [LIMIT and OFFSET](https://duckdb.org/docs/current/sql/query_syntax/limit).
Each query is [written to Parquet](https://duckdb.org/docs/current/sql/statements/copy)
and read back into the checker. Results refer to these concrete files and
queries. DuckDB, Parquet and general SQL evaluation remain outside the theorem.

## Full diff and earliest witness

[Diff](../Arrow/Diff.lean) defines `mismatchRows xs ys` by filtering the
increasing range `[0, max xs.length ys.length)` on unequal optional rows.
`mem_mismatchRows` equates membership with `xs[i]? ≠ ys[i]?`.
`mismatchRows_strict` proves strict ordering, so no index repeats.
`tail_mem_mismatchRows` includes every unmatched trailing position.

`Chunked.diffSlice_eq` derives the complete report from the logical source
slice and candidate using `Chunked.slice_correct` and
`Chunked.decode_eq_logical`. Write `xs = steps.logical source.logical`,
`ys = candidate.logical` and `rows = mismatchRows xs ys`. For any limit,
the report gives both list lengths, `rows.length`, `rows.take limit` and
the first mismatch with both optional values. Consequences include

- `Chunked.diffSlice_first` proves exact agreement with the first-witness
  scan at every limit, including zero. Apply `Chunked.compareSlice_witness`
  to recover the equal-prefix guarantee.
- `Chunked.diffSlice_zero_iff` equates zero mismatches with logical equality.
- `Chunked.diffSlice_rows_length` gives the minimum of the limit and the count.
- `Chunked.diffSlice_count_bounds` places the count between the absolute
  length difference and the longer length.
- `Chunked.diffSlice_rechunk` permits independent changes to each side's
  chunk boundaries when logical rows on that side are preserved.

```lean
import Arrow
open Arrow

example (src dst : Chunked) (steps : Plan) (limit : Nat) :
    (src.diffSlice steps dst limit).mismatchCount = 0 ↔
      steps.logical src.logical = dst.logical :=
  Chunked.diffSlice_zero_iff src steps dst limit
```

The specification uses list indexing to describe each position. The executable
`diffRows` traverses list tails together and increments a counter. Its
tail-recursive accumulator retains at most `max 1 limit` indices in reverse,
so there is always room for the first witness. Only the first pair of values
requires indexing after the scan. Row traversal is linear plus the work of
comparing cells. Both decoded lists are materialized. The bound on recorded
indices does not bound total memory. These complexity observations describe
the implementation and are separate from the functional correctness proofs.

## Permuted predictions

The [by-ID proof guide](keyed.md#what-the-certificate-proves) covers unique
ID validation, total gathers, exact changed positions and independently
replayed block proofs. The same diff scan compares the aligned payloads.
[Token proofs](tokens.md#proof-scope) connect child slices to physical
int32 bytes and certify the first divergence for every changed generation.
[Batch proofs](batches.md#proof-boundary) compare the two partitions of
sample IDs under independent call labels and certify precisely which
membership changes coincide with changed outputs.

[Multi-model proofs](panel.md#what-lean-proves) recover every ID and
answer and prove invariance under independent permutations of each model's
baseline and candidate. The [ARC replay](arc.md) checks the result on
measured choices and binds the exported Lean statement to every normalized row.
[DeliveryOrder](../Arrow/DeliveryOrder.lean) establishes that reassembly of
intact ID and prediction slices in any order preserves join acceptance
and the complete logical result.

## Specification to source

| Rule | Lean implementation and theorem |
| --- | --- |
| [Validity is LSB-first](https://arrow.apache.org/docs/format/Columnar.html#validity-bitmaps). Omitted bitmaps mean all valid. | [Buffers](../Arrow/Buffers.lean) proves `Bitmap.Covers.read` using byte index `i / 8` and bit `i % 8`. `Checked.slice_nullCount` in [NullCount](../Arrow/NullCount.lean) links validity scans and dictionary key lookups to the decoded null count. |
| [Fixed-width primitives](https://arrow.apache.org/docs/format/Columnar.html#fixed-size-primitive-layout) and signed little-endian words. | `loadLE_digits` proves that a word load folds its bytes with radix 256. `WordWidth.signed_range`, `unsigned_range` and `address` prove scalar and buffer bounds. |
| [Binary offsets](https://arrow.apache.org/docs/format/Columnar.html#variable-size-binary-layout) must be ordered even across nulls. | [Segments](../Arrow/Segments.lean) proves `Segments.validate_iff`, comparing a linear check against a global all-pairs specification. `WellFormed.span_bound` and `disjoint` establish range safety and non-overlap. Nulls may hide nonempty bytes. |
| [List offsets](https://arrow.apache.org/docs/format/Columnar.html#variable-size-list-layout) refer to child slots. | [Column](../Arrow/Column.lean) handles a child's own window. `Column.WellFormed.addressable` covers every nested address. `Column.collect_eq_logical` proves equivalence by induction on the column tree. |
| [PyArrow ListArray.values](https://arrow.apache.org/docs/python/generated/pyarrow.ListArray.html#pyarrow.ListArray.values) exposes the underlying child independently of a parent slice. | [The adapter](../scripts/audit.py) serializes the raw offsets and the child's own offset. `Column.hidden_child` proves that changing the child cannot affect a masked parent slot. |
| [Array slicing](https://arrow.apache.org/docs/python/generated/pyarrow.Array.html#pyarrow.Array.slice) shifts metadata while logical slots are preserved. | [Window](../Arrow/Window.lean) proves `collect_slice` and `slice_twice`. [View](../Arrow/View.lean) lifts this result to any plan and proves `null_bytes_unobservable` using non-overlap. |

## Assumptions and checks

The checker enforces the declared view's extents and visible offsets and
recursively checks the whole declared child. It permits padding, nonzero first
offsets, nonzero child offsets, empty values and hidden nonempty spans. It
models array buffers after decoding IPC endianness and compression. Null count
is derived. Supplied metadata counts, UTF-8 validity, IPC framing, alignment,
IPC dictionary updates, unions, structs, run-end encoding and ListView or
BinaryView layouts are outside the model. ListView permits out-of-order
offsets, so applying this adjacency checker to it would be wrong.

Bounds concern an immutable Lean `ByteArray` and natural-number calculations.
JSON transport, extraction from native arrays, native lifetimes, aliasing,
concurrent writes, compiler code generation, hardware behavior and external
implementations are outside the theorem. The JSON adapter is tested on complete
snapshots and may allocate in proportion to the buffers. Materialization is
separate from metadata-only slice selection.

[Audit.lean](../tests/Audit.lean) prints the dependencies of the headline
contracts and checks all theorem declarations under `Arrow` in the proof
library. Allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
`scripts/check.sh` also replays the built modules with Lean's kernel.
[The replay script](../scripts/replay.py) enumerates public proof-library theorem
roots, verifies each exported theorem is present and runs Nanoda on the export
including dependencies. Generated lemmas are included in the reported count.
The corpus in [pyarrow_diff.py](../tests/pyarrow_diff.py) uses a fixed seed,
native buffer snapshots, full value and trace comparison, and a separate
Python list oracle. Full comparisons additionally use native PyArrow scalar
equality under independent partitioning, permutations and length changes.
[CLI tests](../tests/test_cli.py) enumerate every ordered pair of Boolean
sequences of length 0 through 3 with nulls, checking three report limits.
These tests exercise the implementation boundary.

# Who owns each child after filtering?

[English README](../README.md) · [中文说明](../README.zh-CN.md) · [Capture](../scripts/capture_nested.py) · [Offline verifier](../scripts/nested.py) · [Lean theorem](../Arrow/Nested.lean)

Both [the correct writeback](../examples/nested-safe.json) and [the failed writeback](../examples/nested-local.json) contain exactly the following eight structs, in this order.

```json
[{"v":25}, null, {"v":null}, {"v":-25}, {"v":25}, null, {"v":null}, {"v":-25}]
```

Every value and validity buffer in the two recorded IPC item columns agrees byte for byte. All four filtered rows agree too. Only the ownership tags differ. Coordinates below start at zero.

| File row | Row group | Row in group | Selected list | Correct child positions | Faulty child positions |
| ---: | ---: | ---: | --- | --- | --- |
| 3 | 1 | 1 | Four structs | 0–3 | 0–3 and 4–7 |
| 9 | 3 | 0 | Null over one hidden child | None | None |
| 10 | 3 | 1 | Empty | None | None |
| 16 | 5 | 1 | Four structs | 4–7 | None |

`pc.list_parent_indices(batch.column("items"))` returns positions within that batch. In the slice holding row 16 it returns four zeros. The faulty caller passes those indices to `pc.take(filtered.column("id"), parent)`. The whole filtered column starts with ID 3. This is a caller error in the measured PyArrow pipeline.

Gather from the **same batch** as the list, or add the cumulative number of preceding parent rows before gathering from the full table. Use the parent count even when earlier batches contain only null or empty lists. The [capture](../scripts/capture_nested.py) uses the first repair and records both paths after writing and reading Arrow IPC.

## Issue and replay offline

The pinned Lean toolchain and Python 3.10+ standard library suffice.

```sh
lake build
work=$(mktemp -d)
python3 -S scripts/nested.py examples/nested-safe.json --write "$work/Safe.lean"
python3 -S scripts/nested.py examples/nested-safe.json --verify "$work/Safe.lean"
python3 -S scripts/nested.py examples/nested-alt.json --write "$work/Other.lean"

status=0
python3 -S scripts/nested.py examples/nested-local.json --write "$work/Rejected.lean" || status=$?
test "$status" = 1
status=0
python3 -S scripts/nested.py examples/nested-local.json --verify "$work/Rejected.lean" || status=$?
test "$status" = 1
```

All three modes, including the bare command, regenerate and kernel-check a proof. Use a fresh path with `--write`.

| Exit | Interpretation |
| ---: | --- |
| 0 | Lean established the complete ordered writeback contract. |
| 1 | Lean established that this recording fails the contract. |
| 2 | Malformed input, unsupported size, I/O error, `certificate mismatch` or unsuccessful kernel replay. |

The verifier checks the submitted bytes against the issuer's regenerated proof **before** invoking Lean with `--trust=0`. Only the regenerated source goes to Lean. A trailing newline changes the input SHA-256 and invalidates the old proof. Relocation preserves it. The proof contains every typed buffer, including hidden and out-of-view data. Keep cases and proof files private.

`error` reports the first failing stage. Each associated list contains **all** unequal positions in that column compared to the full logical reference. A missing position differs from a present null.

| Stage | Positions | Meaning |
| --- | --- | --- |
| `filter_mask` | `maskErrors` | Captured three-valued Boolean differs from the timestamp expression |
| `filtered_identity` | `selectedErrors` | Wrong file row, group or row in group |
| `filtered_payload` | `nestedErrors` | Wrong nested list, including null versus empty |
| `child_owner` | `ownerErrors` | Wrong parent or slot within a list |
| `child_payload` | `payloadErrors` | Wrong struct state or signed field |

The first owner mismatch includes both tuples. In the failed capture position 4 has `[3,1,1,0]` instead of `[16,5,1,0]`. The complete set of affected positions is `[4,5,6,7]`. All four other error lists are empty.

## Reproduce with PyArrow 27.0.0

Use a little-endian CPU and the pinned package in [requirements-pyarrow.txt](../requirements-pyarrow.txt).

```sh
python3 -m venv .venv
.venv/bin/python -m pip install --only-binary=:all: -r requirements-pyarrow.txt
work=$(mktemp -d)
.venv/bin/python scripts/capture_nested.py "$work/fresh"
for run in safe alt local
do
  cmp "examples/nested-$run.json" "$work/fresh/nested-$run.json"
done
.venv/bin/python tests/nested_diff.py
```

The producer recreates the seven-group [Lean Parquet file](https://github.com/shencebebetterme/lean-parquet/blob/2b3fa2b1b1b7aa7bf13d5c0ae3c460df36bb519c/examples/groups.parquet) locally and checks its SHA-256. Its two original columns are file ID and timestamp. The producer adds a deterministic nested column in memory. The six list chunks, four mask chunks and seven physical row groups split the same 21 rows differently. One source chunk is empty. The first list, its struct values and the projected integer field have physical offsets 7, 2 and 5 respectively.

The expression is `ts < beforeUs AND time_of_day(ts) = atUs`. A null timestamp produces a null flag. Stable filtering keeps only true. With cutoff 48 hours and time 01:00, the selected file rows are `[3,9,10,16]`. The [other recording](../examples/nested-alt.json) uses 52 hours and midnight and returns `[12,15]` with five children. These IDs match [the first DataFusion scan](https://github.com/shencebebetterme/lean-parquet/blob/2b3fa2b1b1b7aa7bf13d5c0ae3c460df36bb519c/examples/groups-safe.json) and [the second scan](https://github.com/shencebebetterme/lean-parquet/blob/2b3fa2b1b1b7aa7bf13d5c0ae3c460df36bb519c/examples/groups-alt.json) at the corresponding predicates. This project needs neither DataFusion nor a sibling checkout.

The [differential suite](../tests/nested_diff.py) reproduces all three JSON files byte for byte. It checks all five named theorems of each freshly issued proof with Lean, leanchecker and Nanoda. It also kernel-checks 35 additional cases, with 23 successes and 12 refusals. The 22 reference Parquet files cover 691 selected children. They include an empty file, all-null or empty outputs, signed limits, a single 256-child list and 64 source rows. Eight erroneous per-chunk gathers redirect 58 children without changing their values. Further tests exercise a supplied IPC file and three independent mask mistakes.

## Capture your own writeback

Provide a bounded local Parquet file with `ts: timestamp[us]` and `items: list<struct<v: int16>>`. The adapter assigns the physical file position as the ID. Optional IPC **files** can supply either observed stage. Use the exact column names and order below, with non-null values in the tag columns.

| Input | Columns |
| --- | --- |
| `--filtered` | `id: uint32`, `group: uint32`, `row: uint32`, `items: list<struct<v: int16>>` |
| `--writeback` | `id: uint32`, `group: uint32`, `row: uint32`, `slot: uint32`, `item: struct<v: int16>` |

```sh
work=$(mktemp -d)
.venv/bin/python scripts/capture_nested.py "$work/input" \
  --parquet source.parquet --before-us 172800000000 --at-us 3600000000 \
  --filtered filtered.arrow --writeback delivery.arrow
python3 -S scripts/nested.py "$work/input/nested.json" --write "$work/Delivery.lean"
```

Omitting `--filtered` runs `Table.filter` with a nullable mask and drop-null behavior. Omitting `--writeback` runs a batch-local flatten and IPC round trip. A supplied filtered view may have a null list with a nonempty physical span. In PyArrow 27.0.0 `list_parent_indices` can include such hidden slots while `list_flatten` omits them. The producer refuses to zip streams of different lengths. Supply the actual flattened IPC file to check such a producer directly.

## What the proof checks

* [Buffer reader](../Arrow/NestedBuffers.lean) validates every visible signed 32-bit boundary, including the terminal offset and boundaries under null lists. List offsets address the child view. Struct and field validity use separate physical offsets. A null struct hides its entire payload. A present struct with a null field occupies a different state. Independent materialization of both views equals reading physical slots.
* [Coordinate lookup](../Arrow/NestedOrigin.lean) numbers every row before filtering. A file position equals the sum of earlier group lengths plus the row within its group. The reference uses the grouped timestamps and the complete logical list column. It ignores the recorded mask, worker output and ownership tags.
* [Composition](../Arrow/Nested.lean) checks the Boolean mask, then separate stable filtering of values and IDs, then slot enumeration and concatenation of the recorded filtered lists. `Arrow.Nested.sound` derives the two **ordered** reference streams. For any tag and child, membership is equivalent to a selected source timestamp and a successful lookup of that exact child in that exact parent. `Writeback.once` rules out duplicate tag writes. `complete` establishes the converse, so the refusal theorem can rule out the semantic contract on the recorded input.
* [Report](../Arrow/NestedReport.lean) checks the counts and change lists. The [typed control](../tests/NestedControl.lean.in) sets one struct validity bit, revealing 311 at slot 1. Field bytes and all owners stay fixed. Lean refutes both the original physical check and the ordered writeback result on that same edit.

### Record and trust boundary

The [versioned JSON](../examples/nested-safe.json) uses exact integers, lowercase hexadecimal buffers and little-endian words. Bits are numbered from the least significant bit. `valid: null` and `fieldValid: null` mean all valid. An array's `offset` and `length` count slots. `fieldOffset` already includes the struct slice. `lists`, `mask`, `filtered` and `flat` preserve physical views. `groups`, `selected` and `owners` contain decoded optional microseconds, triples and quadruples respectively.

The CLI accepts at most 24 groups, 24 chunks per stream, 64 parent rows, 256 visible children per stream, and a physical stop of 256 slots per view. The total buffer budget is 12 KiB and the JSON limit is 256 KiB. Timestamps and the cutoff are nonnegative signed 64-bit microseconds with no timezone. The target lies in one day. The profile handles ordinary List and a single nullable signed Int16 field.

Trust the completeness, order and decoding of the source and observed files, the association of grouped timestamps with source row positions, the exported buffers and tags, and the JSON translation and byte binding. The Parquet digest records provenance. The offline proof cannot authenticate that provenance. It does not establish correctness of Parquet or IPC codecs, arbitrary query engines, native memory lifetimes, or PyArrow itself.

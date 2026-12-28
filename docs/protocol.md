# Snapshot protocol

`arrow-slice` reads one JSON object by path or through standard input.
`--jsonl` reads independent one-line objects on stdin and flushes one response
per line. Use [the adapter](../scripts/audit.py) for Arrow IPC or Parquet files.

```json
{
  "column": {
    "type": "binary",
    "length": 3,
    "offset": 0,
    "validity": "05",
    "offsets": "00000000010000000300000003000000",
    "data": "413f3f"
  },
  "slices": [[0, 3]]
}
```

The result is `{"length":3,"null_count":1,"offset":0,"ok":true,"values":["41",null,""]}`.
Hex encoding is case-insensitive on input and lowercase on output. There is no
`0x` prefix or whitespace inside a hex string. Every byte occupies two hex digits.

## Fields

| Key | Interpretation |
| --- | --- |
| `column` | A single array descriptor. Supply exactly one of `column` and `chunks`. |
| `chunks` | Ordered array of descriptors of the same physical layout. An empty sequence and empty chunks are allowed. |
| `candidate` | Optional object containing exactly one of `column` and `chunks`. Its rows are compared with the selected source rows. |
| `slices` | Optional sequence of `[start, count]` pairs, applied in order. Starts beyond the end return an empty view at the end. Excess counts are trimmed. Omission means no slices. |
| `type` | Required on each descriptor. See the layouts below. |
| `length` | Required number of slots in this view. |
| `offset` | Physical slot index of the first row of this view, default 0. |
| `validity` | Optional hex bitmap. Missing or null indicates all values are valid. When present, it must cover `offset + length` bits. |
| `data` | Hex values buffer for Boolean, integers and Binary layouts, or the index buffer for a dictionary. |
| `index_type` | Signed integer type for dictionary keys. |
| `dictionary` | Separate Binary or LargeBinary descriptor for entries. |
| `offsets` | Required little-endian signed integer buffer for Binary and List layouts. |
| `child` | Required descriptor of the underlying child array for List layouts. |

| Layout | Payload interpretation |
| --- | --- |
| `bool` | One bit per slot, least significant bit first. |
| `dictionary` | One signed key per slot, indexing a separate dictionary relative to its own offset. |
| `int8`, `int16`, `int32`, `int64` | Signed, little-endian, two's complement. |
| `uint8`, `uint16`, `uint32`, `uint64` | Unsigned, little-endian. |
| `binary`, `large_binary` | Byte runs delimited by signed 32- or 64-bit offsets. |
| `list`, `large_list` | Child runs delimited by signed 32- or 64-bit offsets relative to the child's logical beginning. |

The input parser rejects unknown fields, duplicate decoded keys, odd-length
hex strings, floats, exponents, negative numbers and integers above 2⁶³−1.
At most 64 column nodes are accepted per nesting chain. This limit is specific
to the adapter. Theorems quantify over arbitrary finite trees and natural-number
requests. Output integers preserve all 64 bits as JSON integer literals. Use
a parser with exact integers for values outside the safe JavaScript range.

Visible boundaries run from `offset` through `offset + length`, inclusive.
There must be a terminal offset even for an empty Binary or List view. The first
offset may be positive and the terminal offset may fall before padding.
Unused prefix or suffix offsets are ignored. Validation covers the **entire
declared view and every declared child** before taking any requested slices.

## Dictionary columns

[Example with independent offsets](../examples/dictionary.json) · [Correct remapping](../examples/dictionary-recode.json) · [Stale dictionary](../examples/dictionary-stale.json)

The transport accepts top-level, unordered dictionaries. Set `type` to
`dictionary`, `index_type` to `int8`, `int16`, `int32` or `int64`, and `data` to
the little-endian index bytes. The parent's `offset`, `length` and `validity`
describe these keys. The `dictionary` field holds a complete `binary` or
`large_binary` descriptor. The PyArrow adapter also accepts the corresponding
string types, preserving their UTF-8 bytes.

For a valid key `k`, the reader checks `0 ≤ k < dictionary.length` and visits
physical slot `dictionary.offset + k`. For a null key, its bytes can contain
any value. No lookup occurs. An empty dictionary therefore supports an empty
column or one with all keys null. Every chunk can use a different dictionary
with the same index and value types.

| Physical index in the example | Stored key | Dictionary slot | Decoded result |
| ---: | --- | --- | --- |
| 7 | 0 | 1 | `"41"` |
| 8 | Masked | None | `null` |
| 9 | 1 | 2 | `null` |
| 10 | 2 | 3 | `""` |
| 11 | 3 | 4 | `"42"` |

The result reports `null_count: 1` for the index bitmap and
`decoded_null_count: 2` for the logical values. This follows the
[Arrow dictionary null count rule](https://arrow.apache.org/docs/format/Columnar.html#dictionary-encoded-layout).
The extra field appears only when there is a dictionary descriptor.
A raw `chunks: []` carries no type. The file adapter checks its schema
separately even when no batches exist.

With `--trace`, `bytes` locates the key, `valid` describes the index bitmap
and `decoded_valid` describes the resulting value. The nested `dictionary`
trace describes the visited entry or is null for a masked key. Addresses can
identify categories even under `--summary`. Omit `--trace` to avoid exposing them.

## Output

In single-input mode a valid result has `ok`, `offset`, `length`, `null_count` and `values`.
`--summary` omits `values`. Lean counts top-level validity bits and for
dictionaries also follows valid keys to count decoded nulls. It skips payload
decoding in this mode. `--trace` adds one entry per selected row. Byte intervals and
child intervals are half-open. `validity_bit` is `[byte, bit]` or null for an
omitted bitmap. `physical_children` includes the child's own offset. Trace
entries expose slot lengths, including lengths of masked spans.

For [chunked input](../examples/chunks.json), the top-level offset is the logical
index in the concatenated rows. The output `chunks` contains one pair
`[physical_offset, length]` per original chunk. Empty descriptors preserve
batch numbering even if PyArrow elides them. Trace entries include the original
zero-based `chunk` number. The adapter compares native addresses for nonempty
output chunks where addresses are observable.

## Keyed tables

Use [the by-ID protocol](keyed.md) when records may arrive out of order.
It checks the entire ID set and payload assignment across candidate partitions.
Add [`--tokens`](tokens.md) for nonnegative int32 generation lists.
Alternatively, use [`--batches`](batches.md) with an additional
`batch_ids` column in each keyed table. The [fixture](../examples/batches.json)
illustrates independently chunked batch IDs and prediction columns.
The following positional protocol and its exit codes are unchanged.

## Checking a candidate

[wrong-mask.json](../examples/wrong-mask.json) provides a complete example.
Both the source and the candidate are validated. Their decoded layouts must
match when both have descriptors. Logical row equality determines the result.
Independent materialization, padding, masked bytes and chunk boundaries may
differ. A dictionary may be remapped to another index width or decoded to
a plain column with the corresponding value layout.

A successful comparison returns `ok` and `matches` set to true plus the
candidate's `length`, `null_count` and, for dictionary descriptors,
`decoded_null_count`. Only decoded values determine row equality. A failed comparison includes a zero-based `error.row`
and `expected` and `actual` entries. A missing row has `present` set to false.
A present null has `present` and `null` set to true. By default no payloads
are displayed. Use `--trace` for the row addresses and the mismatching values,
or `--trace --summary` for addresses without payloads. Candidate mode always
decodes and compares the logical results, even under `--summary`.

## Full comparison with a bounded report

Pass `--diff-limit N` to compare every logical position and add a top-level
`diff` object on both matches and row mismatches. The flag accepts
a nonnegative integer up to 2⁶³−1. It applies to every line in JSONL mode.
A snapshot without a candidate then gets an `input` error. Invalid input,
invalid layout and incompatible layouts never produce a partial diff.
Omit the flag to retain the original output and first-difference scan.

| Field in `diff` | Meaning |
| --- | --- |
| `expected_length` | Number of source rows after all slices and clamping. |
| `actual_length` | Number of candidate rows across all chunks. |
| `mismatch_count` | Count over the entire longer length. Each unequal position contributes once. |
| `rows` | First `min(N, mismatch_count)` differing positions in strictly increasing order. |

Positions are relative to the sliced result and start at zero. Alignment
is positional. A reorder may change many positions. There is no sorting,
key join or attempt to realign insertions. A missing tail row always differs
from a present row, including a null. Nested lists are compared recursively
and a changed parent counts once regardless of the number of changed children.

For [reordered.json](../examples/reordered.json), `--summary --diff-limit 2` returns
exit status 1. The two lists first differ at row 1, and also differ at rows
2 and 4. The latter falls beyond the end of the source slice.

```json
{
  "diff": {"actual_length": 5, "expected_length": 4, "mismatch_count": 3, "rows": [1, 2]},
  "error": {
    "actual": {"null": true, "present": true},
    "code": "row_mismatch",
    "expected": {"null": false, "present": true},
    "message": "first mismatch at result row 1",
    "row": 1
  },
  "ok": false
}
```

A limit of zero gives `rows: []` and preserves `error.row` on a mismatch.
Even then, `--trace` alone reveals the first differing values. Add
`--summary` to suppress them. On a match `mismatch_count` is zero,
`rows` is empty and the ordinary success fields are unchanged.
The limit bounds the index output. The checker still decodes both columns.

## Failure diagnostics

An invalid result has `ok: false` and `error` with a stable `code`, diagnostic
`message` and, for layout failures, a `path` such as `column.child`.

| Code | Reason |
| --- | --- |
| `layout_mismatch` | The decoded candidate layout differs from the decoded source layout. |
| `row_mismatch` | The first output row with unequal contents or presence. |
| `input` | JSON, fields or hex encoding are invalid for the snapshot schema. |
| `short_validity`, `short_bits`, `short_values`, `short_offsets` | Insufficient bytes for a declared bitmap or values/offsets buffer. |
| `negative_index`, `index_out_of_bounds` | A valid signed key is negative or at least the dictionary length. Dictionary layout errors use a path ending in `.dictionary`. |
| `negative_offset` | A signed offset has its sign bit set. |
| `offset_out_of_bounds` | A boundary exceeds the byte capacity or child length. |
| `descending_offsets` | Adjacent boundaries decrease, including at a null slot. |

Exit status is 0 for success, 1 for rejected single snapshots and 2 for bad
command usage or file errors. JSONL reports each rejection inline and exits
0 after a successful read to EOF.

## Comparison certificates

For a local regression fixture with a candidate, run
`python3 scripts/certify.py case.json --output release-check` after `lake build`.
The script checks the same input bytes twice, once through the JSON diff API
and once through `arrow-slice --emit-lean`. It compiles the proof in a fresh
temporary directory, runs `leanchecker`, checks that all five theorem names
occur in the export and replays the export with Nanoda. The script writes
`Proof.lean` and `report.json` only after successful replay. Omit `--output`
to print just the checked report. The report includes SHA-256 digests of
the input JSON and generated proof, plus the full row list.

| Exit | `scripts/certify.py` | `arrow-slice --emit-lean` |
| --- | --- | --- |
| 0 | Verified equality | Equality proof source on stdout |
| 1 | Verified inequality | Inequality proof source on stdout |
| 2 | Invalid input, tool error or proof unavailable | Invalid input or command error |

`--emit-lean` takes a single file or stdin. It is incompatible with `--jsonl`,
`--diff-limit`, `--summary` and `--trace`. It only emits source. Run the script
for checked results. `lake env lean release-check/Proof.lean` also checks
the file against the current build. Only compile files from trusted sources.

The [emitter](../Arrow/Certificate.lean) uses fixed constructors and numeric
literals for all data. Each declared view replays `Column.validate_iff`.
`ArrowCase.slice` proves storage preservation and the logical selection,
`statistics` checks both lengths and both kinds of null counts, and `checked`
computes every differing position. `positions` proves that at every index
the two optional rows differ exactly when the index belongs to that list.
`decision` gives logical equality or its negation. For dense signed and
unsigned byte columns a [proved sequential reader](../Arrow/Replay.lean)
keeps kernel evaluation linear in the number of bytes traversed per chunk.

The proof starts at the literal decoded buffers. File readers, JSON parsing,
the binding of those literals to the source file, and report serialization
remain outside the theorem. Inspect the literals or regenerate the proof to
compare with a retained snapshot. Both snapshots and proof sources contain
**all bytes**, including masked values, padding and unselected rows.
Use private storage. The script creates its output directory with mode 0700
on POSIX. Work with bounded cases, since replay can use substantially more
memory than running the CLI and large proofs may exceed Lean resource limits.

## Native adapter

```sh
.venv/bin/python scripts/audit.py INPUT --column NAME --batch 0 --slice 7:20 --trace
```

The adapter selects one batch by zero-based index. Alternatively pass
`--all-batches` to read every batch as a separate chunk and apply the plan
to the concatenated logical column. This loads and converts all selected
buffers, so use bounded inputs. IPC files and streams use
record batches as stored. Parquet and Feather v1 use PyArrow batches with a
default maximum of 65,536 rows, adjustable by `--batch-size`. Feather v2 uses IPC.
Strings and large strings use their physical binary layout. Unsupported types
fail explicitly, including nested child types when there are no record batches.
The adapter calls PyArrow's full validation and then uses
the original buffers for a snapshot. Formatted output compares the resulting
view with PyArrow's metadata and values unless `--summary` is requested.
For dictionary columns the adapter captures both sets of buffers and calls
PyArrow's native dictionary decoder to check counts even under `--summary`.

Use `--candidate FILE` to compare with the entire matching column of a second
file, even when the source is a single batch. `--candidate-column NAME` can
select a renamed output. Matching decoded Arrow types are required. The adapter
independently checks the comparison result and the first difference against
the native arrays. A row mismatch returns exit status 1.
Supply `--diff-limit N` for the same report as the Lean CLI, nested under
`lean.diff`. Python checks both lengths, the total and the listed positions
against values read through PyArrow, including under `--summary`.

```sh
.venv/bin/python scripts/audit.py expected.arrow --column label --all-batches \
  --candidate output.parquet --candidate-column prediction --diff-limit 10 --summary
```

In Python, `check_candidate(source, steps, candidate, diff_limit=10, summary=True)`
accepts two `pyarrow.Array` or `pyarrow.ChunkedArray` inputs and a sequence
of `(start, count)` steps. The default `diff_limit=None` disables the
additional report. The adapter returns mismatches with `ok` set to false
and raises an exception on checker disagreement. A saved snapshot includes
the candidate. Replay with a different limit without exporting again.

Saving a reproducer is opt-in with `--save path.json`. The file is created
exclusively with owner-only permissions on POSIX. Its contents include the
original buffers even if only a small slice is queried. Avoid untrusted or
very large inputs. JSON and hex conversion are for debugging bounded batches.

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
| `data` | Required hex values buffer for Boolean, integers and Binary layouts. |
| `offsets` | Required little-endian signed integer buffer for Binary and List layouts. |
| `child` | Required descriptor of the underlying child array for List layouts. |

| Layout | Payload interpretation |
| --- | --- |
| `bool` | One bit per slot, least significant bit first. |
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

## Output

In single-input mode a valid result has `ok`, `offset`, `length`, `null_count` and `values`.
`--summary` omits `values` and counts only the top-level validity bits after
validation. `--trace` adds one entry per selected row. Byte intervals and
child intervals are half-open. `validity_bit` is `[byte, bit]` or null for an
omitted bitmap. `physical_children` includes the child's own offset. Trace
entries expose slot lengths, including lengths of masked spans.

For [chunked input](../examples/chunks.json), the top-level offset is the logical
index in the concatenated rows. The output `chunks` contains one pair
`[physical_offset, length]` per original chunk. Empty descriptors preserve
batch numbering even if PyArrow elides them. Trace entries include the original
zero-based `chunk` number. The adapter compares native addresses for nonempty
output chunks where addresses are observable.

## Checking a candidate

[wrong-mask.json](../examples/wrong-mask.json) provides a complete example.
Both the source and the candidate are validated. Their layouts must match when
both have descriptors. Logical row equality determines the result. Independent
materialization, padding, masked bytes and chunk boundaries may differ.

A successful comparison returns `ok` and `matches` set to true plus `length`
and `null_count`. A failed comparison includes a zero-based `error.row`
and `expected` and `actual` entries. A missing row has `present` set to false.
A present null has `present` and `null` set to true. By default no payloads
are displayed. Use `--trace` for the row addresses and the mismatching values,
or `--trace --summary` for addresses without payloads. Candidate mode always
decodes and compares the logical results, even under `--summary`.

## Failure diagnostics

An invalid result has `ok: false` and `error` with a stable `code`, diagnostic
`message` and, for layout failures, a `path` such as `column.child`.

| Code | Reason |
| --- | --- |
| `layout_mismatch` | The candidate layout differs from the source layout. |
| `row_mismatch` | The first output row with unequal contents or presence. |
| `input` | JSON, fields or hex encoding are invalid for the snapshot schema. |
| `short_validity`, `short_bits`, `short_values`, `short_offsets` | Insufficient bytes for a declared bitmap or values/offsets buffer. |
| `negative_offset` | A signed offset has its sign bit set. |
| `offset_out_of_bounds` | A boundary exceeds the byte capacity or child length. |
| `descending_offsets` | Adjacent boundaries decrease, including at a null slot. |

Exit status is 0 for success, 1 for rejected single snapshots and 2 for bad
command usage or file errors. JSONL reports each rejection inline and exits
0 after a successful read to EOF.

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

Use `--candidate FILE` to compare with the entire matching column of a second
file, even when the source is a single batch. `--candidate-column NAME` can
select a renamed output. Matching Arrow types are required. In this mode,
PyArrow independently verifies the comparison result and the first
difference. A row mismatch returns exit status 1.

Saving a reproducer is opt-in with `--save path.json`. The file is created
exclusively with owner-only permissions on POSIX. Its contents include the
original buffers even if only a small slice is queried. Avoid untrusted or
very large inputs. JSON and hex conversion are for debugging bounded batches.

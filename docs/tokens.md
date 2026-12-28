# Locate the first token that changed for each request

[中文操作说明](../README.zh-CN.md#从逐条生成结果找到第一个变化的-token) · [ID alignment](keyed.md) · [Snapshot protocol](protocol.md)

Two generation workers can finish in different orders. Keep the request ID
with the complete generated sequence. A mismatch at token 5 can change the
entire suffix. The checker reports the earliest divergence for **each**
changed request, even when one output ended before the other.

## Run a reproducible control

```sh
lake build
python3 -m venv .venv
.venv/bin/python -m pip install --only-binary=:all: -r requirements-duckdb.txt
.venv/bin/python scripts/generation_demo.py --certify --trace --output generation-run
```

The [demo](../scripts/generation_demo.py) writes three Parquet files locally.
All 18 request positions move in both worker outputs. It checks every
position using Lean, a Python hash join with PyArrow.take and a DuckDB
full outer join. The SQL query scans up to the longer sequence and takes
the first position with distinct optional values. Using the shorter length
would miss both prefix cases.

| Against 49 reference tokens | Worker tokens | Changed requests | Substitution | Early stop | Extra suffix |
| --- | ---: | ---: | ---: | ---: | ---: |
| Injected changes | 48 | 5 | 2 | 2 | 1 |
| Repaired writeback | 49 | 0 | 0 | 0 | 0 |

The demo exits 0 when the negative and positive controls both behave as
expected. It saves `comparison.json` and, with `--certify`, two replayable
proof directories. Omit `--output` to use disposable files. Supply
`--input DIRECTORY` for existing `reference.parquet`, `raw.parquet` and
`repaired.parquet` files with columns `sample_id` and `tokens`. This paired
demo requires at least one raw change and zero repaired changes. Use the
following single-comparison command in a deployment check.

## Compare a single writeback

```sh
.venv/bin/python scripts/keyed.py generation-run/reference.parquet \
  --id sample_id --column tokens --candidate generation-run/raw.parquet \
  --tokens --trace --diff-limit 2 --certify generation-proof
# Exit 1. First changed request is source row 0, candidate row 17, ID 0.
python3 scripts/certify.py --by-id --tokens generation-proof/snapshot.json --output replay
# Exit 1. The complete proof still contains all five witnesses.
```

Repeat `--candidate` to concatenate worker partitions in argument order.
Candidate positions span all partitions. Use `--candidate-id request_id` or
`--candidate-column generated_ids` if names differ. To restore the entire
worker table in reference order, add [`--save-take order.arrow`](keyed.md#restore-the-candidates-source-order).
The comparison supports IPC files, streams, Feather and Parquet inputs.

```python
from pathlib import Path
from scripts.keyed import check_files

run = Path("generation-run")
result = check_files(
    run / "reference.parquet", [run / "raw.parquet"],
    id_column="sample_id", column="tokens", tokens=True, trace=True,
    diff_limit=2,
)
print(result["lean"]["tokens"]["first"])
```

For live Arrow buffers call
`check_keyed(source_ids, source_lists, worker_ids, worker_lists, tokens=True)`
from the same module. All four columns may have independent chunk boundaries.

| Exit | Single-comparison result |
| ---: | --- |
| 0 | All IDs have exactly the same token lists. |
| 1 | The ID sets agree. At least one token list changed. |
| 2 | The inputs cannot be compared, the independent checks disagree or proof generation failed. |

### Input and output contract

* Give each request one non-null integer ID. Both sides require the same
  unique ID set. Missing, duplicate and unexpected requests prevent a verdict.
* Use List or LargeList of signed int32 on both sides with matching layout.
  Visible token IDs range from 0 to 2,147,483,647. Empty lists are valid.
  `null_sequence`, `null_token` and `negative_token` reject invalid generations.
  The adapter checks types even with zero batches. Native `chunks: []` has
  no physical type descriptor. Padding and slots outside a slice cannot
  contribute logical tokens.
* Compare the same token vocabulary and prompt policy. The checker takes
  every stored token literally, including zero, padding and any EOS marker.
  It performs no tokenization, detokenization, EOS trimming or prompt removal.
* `lean.diff` counts differing **requests**. `lean.tokens.expected_count` and
  `actual_count` sum the **tokens** across the two complete exports.
  The three event counts partition the changed requests.
* `tokens.changes` retains up to `--diff-limit N` witnesses in reference
  row order. `tokens.first` remains available for N = 0 and is null for a
  match. All row and token indices start at zero. A shorter sequence can
  still have a substitution before it ends.
* `--trace` includes the ID and the two differing token IDs for each
  retained witness. A missing token is JSON null. The first witness also
  gets `tokens.addresses`, with no address on the missing side. Complete
  sequences stay out of the native report. `--summary` suppresses IDs and
  token values even with `--trace`. Lengths, positions and address metadata
  can still be visible.

| Expected | Actual | First index | Event | Expected token | Actual token |
| --- | --- | ---: | --- | --- | --- |
| `[7, 8, 99]` | `[7, 99]` | 1 | `substitution` | 8 | 99 |
| `[0, 99]` | `[0]` | 1 | `early_stop` | 99 | null |
| `[]` | `[0]` | 0 | `extra_suffix` | null | 0 |
| `[]` | `[]` | — | match | — | — |

Here `early_stop` means **strictly shorter matching prefix**. It identifies
a sequence relation. Determining why decoding ended requires model logs.

**Privacy.** `--certify` always writes a complete private snapshot, Lean proof
and `report.json`. These files include IDs, tokens and potentially hidden
bytes. The Python wrapper's `certificate` contains every changed position
irrespective of the native limit. It exposes every witness ID and token pair
only with `--trace` without `--summary`. The standalone `scripts/certify.py`
prints the complete unredacted record. Use new private directories.

## Inspect a sliced List without Python packages

```sh
.lake/build/bin/arrow-slice --by-id --tokens --trace examples/tokens.json
# Exit 1. Rows [0, 1, 2], one event of each kind.
python3 scripts/certify.py --by-id --tokens examples/tokens.json --output sliced-proof
```

The [fixture](../examples/tokens.json) has mismatched chunk boundaries,
masked slots and nonzero parent and child offsets. For request ID 42 the
first five tokens match. At index 5, 15 changes to 16. Both physical parent
slots are 1 in their respective chunks. Parent offsets count child slots.

| Side | Chunk | Child base | Request span | Child slot | Byte interval |
| --- | ---: | ---: | --- | --- | --- |
| Expected | 0 | 2 | [1, 8) | 2 + 1 + 5 = 8 | [32, 36) |
| Candidate | 1 | 3 | [2, 10) | 3 + 2 + 5 = 10 | [40, 44) |

The [PyArrow check](../scripts/token_reference.py) takes the corresponding
child slice, checks that it retains the data buffer and reads the signed
little-endian value directly at the traced byte offset.

## Measured Qwen2.5 generation exports

One [Lean Quantization](https://github.com/shencebebetterme/lean-quantization)
greedy generation experiment exported 128 requests with signed int64
`sample_id` and `tokens: list<int32>`. The files contain generated tokens
only, including EOS when present. Each generation has 1–16 tokens. Parquet
row groups contain up to 17 requests. Both candidate tables reverse the
physical order. These results describe that experiment and its negative
control. The repository contains no weights or full model outputs.

| Export | Requests moved | Total tokens | Changed requests | First differing index → number of requests |
| --- | ---: | ---: | ---: | --- |
| Reference | 0 | 1,760 | 0 | — |
| Raw | 128 | 2,024 | 128 | 0 → 107, 1 → 14, 2 → 4, 3 → 2, 5 → 1 |
| Repaired | 128 | 1,760 | 0 | — |

All 128 raw mismatches are substitutions at the first unequal position.
The France-capital request, ID 0, moves from row 0 to row 127. Its first
five tokens agree. Token index 5 changes from 12095 to 279 and the
generation length changes from 8 to 16. The complete raw and repaired comparisons passed Lean, leanchecker and
Nanoda replay. With 16-row proof chunks on this machine, the two runs
together took 116 seconds. The largest observed process used about 1.3 GiB
of resident memory. Runtime and memory depend on input sizes and hardware.

```sh
MALLOC_ARENA_MAX=2 OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=1 \
  .venv/bin/python scripts/generation_demo.py --input "$QWEN_EXPORT_DIR" \
  --trace --certify --output qwen-evidence
```

The checked Parquet byte digests below identify the measurement. Rewriting
the same logical values with a different Parquet writer may change them.

| File | SHA-256 |
| --- | --- |
| reference.parquet | `cce874c206993250bce88f542f42922282d2fa34b53d11a53e778683a2c4a883` |
| raw.parquet | `729d9835beeb50fd119939075ee27490e175ee1b8f8d011101bbe098a6ec2f02` |
| repaired.parquet | `b48be81a903d8e48793d3e94bdde0b94eb9edb751b58a172e2a7e8f04f6a31a1` |

## A large writeback with identical totals

```sh
.venv/bin/python scripts/keyed_scale.py --tokens --rows 100000 --partitions 8
```

This [synthetic Parquet test](../scripts/keyed_scale.py) assigns integer IDs
above 2⁵³ and generation lengths from 1 through 31. Eight worker partitions
write their rows in reverse order. Of 100,000 requests, 99,992 move.
Both sides have **1,599,925 tokens**, yet 101 sequences change. The 34
shorter prefixes and 34 extra suffixes cancel in the aggregate. Another
33 substitutions leave lengths unchanged. The native checker, PyArrow
and DuckDB compare all changed positions, lengths, event kinds and first
divergences. The test also checks the original worker row against the
partition schedule. It runs without generating a concrete proof.

## Proof scope

The 15 roots comprise seven [ID comparison theorems](keyed.md#what-the-certificate-proves)
and eight token theorems. The concrete proof includes all Arrow chunks,
both token totals, all three event counts, every differing request with
its ID, both original positions, lengths and first optional token pair.

1. [TokenWindow](../Arrow/TokenWindow.lean) proves the linear child scan
   agrees with materialized rows. `slice` and `token_slice` give parent
   and within-request slicing laws. `child_at` and `byte_range` connect
   token indices to the original child buffer and prove the access fits.
2. [TokenDiff](../Arrow/TokenDiff.lean) proves the valid encoding is exact.
   `describe_first` proves earlier equality, a differing pair, the longest
   common prefix and strict-prefix classification. `First.index_iff`
   characterizes the unique earliest differing index.
3. [Tokens](../Arrow/Tokens.lean) proves `check_iff` for logical inputs.
   `Certified.rows` links every witness to the original complete ID diff.
   `witness` locates both ID/sequence entries. `first` also accounts for
   every earlier request. `counts`, `bounded` and `decision` establish the
   count sum, truncated order and equality up to permutation. `replay_eq`
   connects the kernel evaluator to this check.

Proofs start at literal Arrow bytes. They assume the selected files and
input IDs correspond to the intended experiments. File decoding, JSON
serialization, trace rendering, SQL, model execution and model quality
are outside the proof. The gate checks observed sequences only.

A small display limit does not bound memory. Certification defaults to
16 Parquet rows per chunk in token mode, adjustable with `--batch-size`.
The final proof covers all chunks together. IPC and in-memory inputs keep
their own boundaries. A long individual sequence or a large full export
may require substantially more memory than the native comparison.

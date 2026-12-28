# Did a request run with the same batch members?

[中文操作说明](../README.zh-CN.md#批内同伴改变没换位置的样本也可能改判) · [ID alignment](keyed.md) · [Lean proofs](../Arrow/Batches.lean)

**Sample 527 stays in batch 65, slot 7, with the same input.** Exchanging
samples 0 and 520 changes its prediction from negative to positive. Joining
on sample ID, checking the batch number and counting eight requests per
call all miss the change in its input context. Its batch loses ID 520 and
gains ID 0.

The [measured DistilBERT SST-2 experiment](https://github.com/shencebebetterme/lean-quantization/blob/8a791fae57ab73016c3a33f108368794c3730673/examples/distilbert/BATCH.md)
records a dynamically quantized CPU run. The Arrow gate compares two
independent properties for every ID. Did the **set of samples in its
inference call** stay the same? Did its **recorded output** stay the same?

| Full validation export (872 samples) | Rows moved | Membership changes | Changed quantized score pairs | Class changes | Changed FP32 score pairs |
| --- | ---: | ---: | ---: | ---: | ---: |
| Exchange IDs 0 and 520 before inference | 2 | 16 | 16 | 1 | 0 |
| Sort those outputs back into ID order | 0 | 16 | 16 | 1 | 0 |
| Restore the original groups and reverse slots within each call | 872 | 0 | 0 | 0 | 0 |

The last row uses separately measured outputs for the reversed schedule.
It shows that a change of row order can preserve both properties in this
run. The checker makes no assumption that a particular model is invariant
under reorderings.

## Replay the two affected batches locally

```sh
lake build
python3 -m venv .venv
.venv/bin/python -m pip install --only-binary=:all: -r requirements-duckdb.txt
.venv/bin/python scripts/distilbert_batches.py --certify-scores --output sst-run
```

The [offline demo](../scripts/distilbert_batches.py) uses the [16 measured
rows](../examples/distilbert-batches.csv) in the two complete batches.
It needs neither weights nor a model runtime. It reconstructs the input
schedules, writes Parquet files with DuckDB, and checks the result against
SQL window aggregates, PyArrow and Lean. The rerun uses the
[SQL plan](../scripts/distilbert_plan.sql) to join worker requests to
their original group, reverse the eight slots and allocate fresh batch
IDs. A full outer join prevents extra or missing requests from disappearing.
The plan rejects null or repeated IDs and checks that every original call
has each slot from 0 to 7 exactly once. These are the requirements of this
eight-slot example. The general Arrow checker allows variable batch sizes.
The plan contains only IDs and slots. A separate join attaches the scores
observed under that schedule. In deployment the plan must drive an
actual inference call. Sorting or changing metadata on stale outputs
cannot recover those scores.

The demo exits 0 when all controls pass. Omit `--output` for disposable
files. Without any certificate option it performs the native comparisons.
`--certify` additionally checks two complete prediction proofs. The
`--certify-scores` option includes those proofs and three more for the
swapped and repaired quantized score words and the swapped FP32 control.

| File in `sst-run/` | Meaning |
| --- | --- |
| `reference.parquet` | Ordered requests, original calls and measured outputs |
| `swapped.parquet` | Two inputs traded places before inference |
| `resorted.parquet` | The same measured swapped outputs sorted by ID |
| `rerun_plan.parquet` | Fresh batch IDs, restored membership, reversed slot order |
| `repaired.parquet` | Plan plus the corresponding measured control outputs |
| `proof-*/` | Full private snapshot, generated Lean and replay record for each requested proof |
| `report.json` | Observed counts, input digests and the ID 527 witness |

In the excerpt, ID 527 is at **row 15**. Its execution batch and slot are
65 and 7 in both the reference and swapped calls. The full export puts
it at row 527. The two logit pairs are approximately
`[0.10394036, -0.03042774]` and `[-0.38753647, 0.44782606]`.
A pair is stored as a uint64 with the first binary32 bit pattern in the
high 32 bits and the second in the low 32 bits. This comparison preserves
all bits. The Python loader separately computes class 0 or 1 using the
larger finite logit and chooses 0 on ties.

## Gate a worker table

```sh
.venv/bin/python scripts/batches.py sst-run/reference.parquet \
  --candidate sst-run/swapped.parquet --id sample_id --batch-id batch_id \
  --column prediction --trace --diff-limit 1 --certify sst-run/audit
# Expected exit 1. Sixteen contexts differ and exactly one prediction differs.
python3 scripts/certify.py --batches sst-run/audit/snapshot.json --output sst-run/replay
# Expected exit 1. Rechecks all positions, witnesses and the first label change.

.venv/bin/python scripts/batches.py sst-run/reference.parquet \
  --candidate sst-run/repaired.parquet --id sample_id --batch-id batch_id \
  --column prediction --summary
# Exit 0. All groups and all predictions agree.
```

A file with the same FP32 score pairs can still fail the batch contract.
Set `--column fp32_bits` on the swapped comparison. The output has
`predictions_match: true` and `batches_match: false` and exits 1. Use the
[ordinary keyed gate](keyed.md) if your contract covers only the outputs.

```python
from pathlib import Path
from scripts.batches import check_files

root = Path("sst-run")
r = check_files(
    root / "reference.parquet", [root / "swapped.parquet"],
    id_column="sample_id", batch_column="batch_id", column="prediction",
    diff_limit=0, trace=True,
)
assert r["lean"]["batches"]["first_overlap"]["id"] == 527
assert r["lean"]["batches"]["first_overlap"]["missing_id"] == 520
assert r["lean"]["batches"]["first_overlap"]["added_id"] == 0
```

For in-memory PyArrow inputs use
`check_batches(ids, batch_ids, outputs, worker_ids, worker_batch_ids, worker_outputs)`.
The six arrays can be independently sliced or chunked.

### Data contract

* Use one non-null integer sample ID per row, unique within each run.
  Both sides must cover exactly the same IDs. Predictions accept the
  [keyed value profile](keyed.md#snapshot-schema-and-result), including nulls.
* Every row requires a non-null integer identifying its **execution call**.
  The batch ID may differ between runs. Within one run the ID must refer
  to one complete call, including across files. Combine worker and local
  call numbers into a unique ID before export if workers recycle numbers.
  Include any real batch companions that can affect inference. Unobserved
  inputs, padding rows and repeated invocations cannot be inferred.
* Use `--candidate` repeatedly for worker partitions. Name alternate fields
  with `--candidate-id`, `--candidate-batch-id` and `--candidate-column`.
  File order defines the concatenated candidate row numbers. The gate uses
  explicit execution IDs regardless of Arrow chunk boundaries, Parquet row
  groups or Parquet reader `--batch-size`.
* The contract compares membership sets, including each sample itself.
  Sizes include that sample. The witness for a lost or gained peer must
  be a **different** sample. Within-batch order and the physical slot are
  outside this contract. Record and compare a separate slot column with the
  keyed gate if order matters.

### Reading a report

| Field in `lean` | Meaning |
| --- | --- |
| `moved_count` | IDs at a different physical row in the concatenated candidate |
| `diff` | Exact changed output count and bounded source positions |
| `first_prediction` | Both row positions of the first differing output, when present |
| `batches.mismatch_count` | Number of **samples** whose membership sets differ |
| `batches.rows`, `batches.changes` | Up to N affected reference rows and membership witnesses |
| `batches.overlap_count`, `batches.overlap_rows` | Count and bounded positions where both output and context changed |
| `batches.first`, `batches.first_overlap` | Earliest context change and earliest joint change, retained at N = 0 |

All indices are zero-based. A split loses peers and a merge adds peers.
The first missing and added IDs are chosen in reference row order. Null
in either witness field denotes absence of a difference in that direction.
`--trace` reveals identifiers and first output values. Use `--summary`
to suppress them even with `--trace`. The default limit is 10. An optional
`--save-take order.arrow` exports the full row permutation for inspection.

Single comparisons exit 0 for both properties passing, 1 for a difference
in either property and 2 for an invalid contract or failed check. Rejected
inputs have no partial diff, take plan or certificate. In addition to ID
errors, `batch_length` identifies an unequal column length and
`null_batch_id` identifies a missing call identifier.

**Keep evidence private.** `--save` and `--certify` persist all input
buffers, including masked and out-of-window data. A certificate covers
all changes irrespective of `--diff-limit`. Console redaction does not
redact the saved files or standalone certificate output.

### Large tables

[The PyArrow regression](../tests/batches_diff.py) uses 100,000 samples
in 12,500 renamed calls of eight. Exchanging the first request and the
first member of the last call changes 16 memberships. A single changed
prediction on the final row must recover the lost ID 99,992 and gained
ID 0 with a display limit of zero. Additional split and merge tests
exercise a single 10,000-member call. The Lean implementation constructs
two group indexes once per run. It never materializes all pairs of peers.

## Replay all 872 samples

The source experiment lives in [Lean Quantization at commit
8a791fa](https://github.com/shencebebetterme/lean-quantization/tree/8a791fae57ab73016c3a33f108368794c3730673/examples/distilbert).
With the two repositories checked out alongside each other, run the
following command. The full capture is optional.

```sh
MALLOC_ARENA_MAX=2 OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=1 \
  .venv/bin/python scripts/distilbert_batches.py \
  --logits ../lean-quantization/examples/distilbert/evidence/context/logits.csv \
  --certify-scores --output full-sst
```

The loader also reads `evidence/logits.csv`. Use `--controls` to supply
its location explicitly. The two ordered baselines must agree bit-for-bit
and all 16 bundled records must match. The excerpt contains model outputs
and numeric IDs only. It redistributes no sentences, reference annotations
or model weights. The bundled CSV has SHA-256
`3b3ea1b2f410e2477fc3393e6b830d71f6fda25c633752478370967ac538e67c`.

| Source | Columns in the excerpt | SHA-256 of the complete CSV |
| --- | --- | --- |
| [Context captures](https://github.com/shencebebetterme/lean-quantization/blob/8a791fae57ab73016c3a33f108368794c3730673/examples/distilbert/evidence/context/logits.csv) | `idx`, `reference`, `swapped`, `fp32`, `fp32-swapped` | `c975b337bcab84ec8aaa68471b2eb0a756eb54c2ca2f7d657f4ea5ed5ca5d154` |
| [Schedule captures](https://github.com/shencebebetterme/lean-quantization/blob/8a791fae57ab73016c3a33f108368794c3730673/examples/distilbert/evidence/logits.csv) | `reversed/recode`, `reversed/fp32` joined by `idx` | `0865237a0c1ba2b4016f89d77e0decebc2e0cc7f8248091d082e0ddc17d957b8` |

## Proof boundary

Each certificate has 19 roots. The seven ordinary ID proofs and the
additional membership proofs share the same two physical ID columns.
The [four-row fixture](../examples/batches.json) is a minimal independent
example for the native executable.

```sh
.lake/build/bin/arrow-slice --by-id --batches --trace examples/batches.json
# Exit 1. ID 104 stays at row 3 and loses peer 103.
```

1. [BatchIndex](../Arrow/BatchIndex.lean) stores the first member and
   first member assigned elsewhere in each group. `Index.first_eq`
   proves a tree lookup returns the same first conflicting row as a full
   scan. `Index.size_eq` proves the group count. Two indexes avoid
   enumerating all pairs in each batch.
2. [BatchMembers](../Arrow/BatchMembers.lean) proves each direction of set
   inclusion against original ID/batch entries. A present witness belongs
   to the first group and is absent from the second. An absent witness
   establishes inclusion.
3. [Batches](../Arrow/Batches.lean) proves that the changed list contains
   exactly every affected row, once, in reference order. `Certified.witness`
   proves both positions, batch labels, sizes and the two inclusion tests.
   `Facts.distinct` ensures neither peer witness can be the sample itself.
   `Certified.together` characterizes an empty membership report. For any
   two IDs, they ran together on one side if and only if they ran together
   on the other, even if the execution labels changed.
4. [BatchOutputs](../Arrow/BatchOutputs.lean) transfers a membership
   witness to both output rows with the same ID, proves the exact overlap
   and characterizes the joint decision. `ArrowKeyedCase.firstPrediction`
   checks the first changed output directly against both literal inputs.
   In the 872-row class comparison these entries are `(527, 0)` and
   `(527, 1)` at row 527 on their respective sides.

Lean, leanchecker and Nanoda verify the claims starting at literal Arrow
buffers. File decoding, measurement provenance, scheduling, SQL, conversion
of logits to integer words or classes, and the model itself remain outside
the proof. Joint changes show co-occurrence. Establishing causality requires
a controlled intervention such as the source experiment. The checker
materializes complete inputs. Use native comparison for large exports and
retain full certificates where replay resources permit.

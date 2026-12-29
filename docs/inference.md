# Check a partitioned ONNX writeback

Run a classifier once as a full batch and again as three logical workers.
Each worker predicts mini-batches on its own subset. A worker can finish
early, so file order need not match source row order. An ID must travel with
its value through the writeback.

In this [executable example](../scripts/inference_demo.py) both outputs
have **130 records, the same IDs and exactly the same class histogram**.
The correct output moves 128 records. A deliberately stale output keeps
the source labels in their original sequence while shuffling the IDs.

| Compared with the source | Positions moved | Class counts | Different values by row position | Different values by ID |
| --- | ---: | --- | ---: | ---: |
| Correct partitioned writeback | 128 | 38, 55, 37 | 90 | **0** |
| Stale labels from the original queue | 128 | 38, 55, 37 | 0 | **90** |

This is a reproducible fault injection. The worker order is fixed. The
example demonstrates the data contract at the model output boundary.
It makes no claim about failure rates in deployed systems.

## Run it

Use Python 3.13 with the pinned wheels and the repository's Lean toolchain.

```sh
lake build
python3 -m venv .venv
.venv/bin/python -m pip install --only-binary=:all: -r requirements-inference.txt
.venv/bin/python scripts/inference_demo.py --certify --output wine-run
```

The demo exits successfully when it recovers both expected outcomes,
including the deliberately broken writeback. It also checks that a missing
partition, a repeated partition and a null ID are rejected before comparison.
Omit `--output` to discard all files when the command finishes. Omit
`--certify` to run the native checks without generating concrete proofs.

The output directory contains the locally trained `classifier.onnx`, the
source predictions in `expected.parquet`, two sets of three partitions,
a null-ID example and a JSON report. With `--certify`, both
`proof-aligned/` and `proof-stale/` contain complete snapshots, Lean
proofs, replay records and the exported `order.arrow` take. Each proof is
checked against the files and take after independent Nanoda verification.
Keep these files private when using real predictions. The directory must be new.
[The recorded run](../examples/wine-writeback.json) includes model, snapshot,
proof and partition digests. They refer to the pinned local run and can
change with toolchain, library or platform differences.

## Inspect one failure

```sh
.venv/bin/python scripts/keyed.py wine-run/expected.parquet --id sample_id --column label \
  --candidate wine-run/stale-2.parquet --candidate wine-run/stale-0.parquet \
  --candidate wine-run/stale-1.parquet --candidate-column prediction --trace --diff-limit 5
# Expected exit 1. The first five changed source rows are [0, 1, 3, 4, 6].
.venv/bin/python scripts/verify_keyed.py wine-run/proof-stale/snapshot.json wine-run/proof-stale/Proof.lean \
  --expected wine-run/expected.parquet --id sample_id --column label --batch-size 19 \
  --candidate wine-run/stale-2.parquet --candidate wine-run/stale-0.parquet \
  --candidate wine-run/stale-1.parquet --candidate-column prediction --take wine-run/proof-stale/order.arrow
# Expected exit 1. File and certificate replay recovers all 90 changed rows.
```

Replace `stale` with `aligned` throughout for a matching check. Use the
same file contents, partition order, batch size and column names in both runs.
A repeated or missing partition, or a null key, returns exit 2. For your
own tables see [the API, input schema and certificate contract](keyed.md).

## Independent checks and proof boundary

* A NumPy reference computes squared distances in float64. The ONNX graph
  standardizes 13 features and maximizes `2 x · c − ‖c‖²` over three class
  centroids in float32. [ONNX Runtime](https://onnxruntime.ai/docs/api/python/api_summary.html)
  runs on CPU. The reference checks each returned integer class index, both
  for a single batch and for 17-row mini-batches. The graph uses
  [ArgMax](https://onnx.ai/onnx/operators/onnx__ArgMax.html) with first-index ties.
* Each source row gets its original dataset ordinal as an int64 ID. The
  expected predictions use int8 and the workers write int32. The demo
  dispatches source positions by remainder modulo three, writes each
  partition in reverse position order and consumes workers 2, 0, 1.
  Only the stale writeback substitutes the unchanged sequence of labels.
* A Python hash join plus PyArrow.take and a separate DuckDB
  `FULL OUTER JOIN` with `IS DISTINCT FROM` recover every changed source
  position from the files. The native Lean executable independently joins
  the four Arrow columns by sorting numerical IDs. The demo then applies
  [the complete Lean take vector](keyed.md#restore-the-candidates-source-order)
  to the actual worker table and checks that it recovers the source IDs
  and reproduces the exact SQL differences.
* Each certificate checks the literal bytes of all four columns. Lean
  proves the IDs form a bijection and gives a global theorem for every
  position. In the valid case the ID/value pairs form a permutation. For
  the stale output Lean proves the negation and the exact changed set.
  The concrete `takeIndices` literal is the unique permutation that recovers
  every source ID. Nanoda independently checks the exported theorem dependencies.
  The proof starts at Arrow buffers. File decoding, model execution, the
  provenance of sample IDs and classifier accuracy are outside the theorem.

## A larger regression without a model

```sh
.venv/bin/python scripts/keyed_scale.py --rows 1000000 --partitions 8
```

[This stress test](../scripts/keyed_scale.py) generates Parquet files with
unique int64 IDs above 2⁵³. Every 101st source label is null. The eight
workers return partitions in reverse order and rows in descending order
inside each partition. Every 10,007th source label changes, starting at
row zero. The native Lean check, PyArrow and DuckDB recover **all 100
changed rows**, including a null replaced with zero. Exactly **999,992
IDs** move. The script checks every index before printing the first five.
This exercises the executable on synthetic data. No million-row proof is
generated. The in-memory workflow scales with the full table size.

## Data and attribution

[Aeberhard, S. and Forina, M. (1992). Wine. UCI Machine Learning Repository.](https://doi.org/10.24432/C5PC7J)
The [dataset page](https://archive.ics.uci.edu/dataset/109/wine) lists
the [CC BY 4.0 license](https://creativecommons.org/licenses/by/4.0/).
The example uses the [scikit-learn copy](https://scikit-learn.org/stable/modules/generated/sklearn.datasets.load_wine.html)
bundled in scikit-learn 1.8.0. The first 16 rows of each class train the
centroids and normalization statistics. The other 130 records form the
writeback workload. This fixed split is for repeatable integration tests.

The script verifies SHA-256
`3a28849ef2366c4b9d4e382b3fa5624a66f693c04d7fdcf43c529bbb0bb338d7` over
the row-major little-endian float64 feature matrix followed by little-endian
int64 class IDs. The script and model metadata include the attribution and
the transformations performed. No dataset or weights are stored in Git.

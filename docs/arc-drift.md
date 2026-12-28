# Check a new model run against a previous run

A previous and a current run can have identical accuracy, answer
histograms and **every question ID in every transition group**, while
two requests received each other's answers. This page shows a
reproducible negative control using measured choices. The swap is
deliberately injected.

Run [the three-model replay](arc.md#two-identical-vote-changes-with-opposite-effects)
first. Keep `arc-run/three/questions.parquet` as the reference. The same
file can test a new deployment with no model data available to the reader.

## Reorder workers and models

With the original evaluator's Parquet files, place Helium first and
use seven queues instead of three.

```sh
.venv/bin/python scripts/arc_panel.py "$RUN/data" --models he qwen q3 \
  --variants raw --workers 7 --batch-size 31 --verify-runs \
  --against arc-run/three/questions.parquet --output arc-run/reordered
```

The measured run moved 21,197 of 21,288 input rows. The reference
model order is Qwen2.5, Qwen3, Helium. The new order needs the model
positions `[2, 0, 1]` from that reference. The check found **zero
differences** in 21,288 choices across both paths.

Each requested candidate name must be present in the reference.
For each candidate, the adapter requires the same sample IDs, splits,
local row numbers, gold labels, option counts and model names. It
gathers both sets of predictions by model name and submits each slot
of each model to the native Lean ID join and PyArrow `take`. It reads
actual decisions from the previous output. Its derived flags, worker
positions and file positions are irrelevant to this check.

[ModelOrder](../Arrow/ModelOrder.lean) proves `named_delivery`. If whole
named model tracks are permuted and each prediction table is split and
reassembled independently in paired ID/value slices, a successful join
stays successful. Each question keeps the same set of named votes with
multiplicities and the same joint outcome. The general result permits
different physical positions. The CLI requires unique names.

## Swap two neighboring wrong answers

These two adjacent ARC-Easy answers are from the [recorded model
runs](arc.md#evidence-and-scope). Both have gold A. Qwen3 and Helium
each chose A on both paths.

| Sample ID | Local row | Qwen2.5 recode | Measured direct | After simulated swap |
| ---: | ---: | --- | --- | --- |
| 1,857 | 685 | B | C | D |
| 1,858 | 686 | B | D | C |

Both records still have events `[replacement, retained, retained]`.
Every model's histogram and score, the majority choice and both
unanimity indicators remain the same on this pair.

Work on a fresh copy of the Parquet projections. This takes no weights.

```sh
.venv/bin/python - <<'PY'
from pathlib import Path
import shutil
import pyarrow as pa
import pyarrow.parquet as pq

run = Path("arc-run/three")
copy = run / "swapped"
shutil.copytree(run / "reconstructed", copy)
file = copy / "qwen/raw/decisions.parquet"
table = pq.read_table(file)
assert table["sample_id"].slice(1857, 2).to_pylist() == [1857, 1858]
labels = table["prediction"].to_pylist()
assert labels[1857:1859] == [2, 3]
labels[1857:1859] = [3, 2]
column = pa.array(labels, type=table["prediction"].type)
table = table.set_column(table.schema.get_field_index("prediction"), "prediction", column)
pq.write_table(table, file, row_group_size=100)
PY
.venv/bin/python scripts/arc_panel.py arc-run/three/swapped --models qwen q3 he \
  --variants raw --against arc-run/three/questions.parquet --output arc-run/negative
# Expected exit 1. Both changed choices belong to the candidate table.
cmp arc-run/three/patterns.parquet arc-run/negative/patterns.parquet
```

On the pinned stack the resulting `patterns.parquet` files are
byte-identical. In `questions.parquet` every column except `candidate`
agrees. Inspect `against.variants.raw` in the JSON report.

```json
{
  "checked_choices": 21288,
  "different_choices": 2,
  "different_questions": 2,
  "first": {"sample_id": 1857, "model": "qwen", "side": "candidate"}
}
```

`differences.parquet` contains every changed choice, including the
variant, sample ID, model, side, prior and current option. A matching
comparison produces an empty table with the same schema. Keep it private.

The first witness follows split and row order, then the current model
order, then baseline before candidate. `--against` exits 1 for an actual
choice difference and 2 for invalid or incomparable inputs. This can
be combined with `--require-stable`, which checks agreement between
CPU paths *within* the current run. Both checks must pass for exit 0.

## Verify each historical difference

Combine `--against` and `--certify`. Keep the original reference in a
separate directory. For example, repeat the injected swap with proofs.

```sh
.venv/bin/python scripts/arc_panel.py arc-run/three/swapped --models qwen q3 he \
  --variants raw --against arc-run/three/questions.parquet --certify \
  --output arc-run/verified-negative
# Expected exit 1, including after both successful replays.
```

The result includes the current matrix proof and a second proof for
the history. The latter compares six slots per question, in this order.

| Index | Model | Slot |
| ---: | --- | --- |
| 0 | Qwen2.5 | baseline |
| 1 | Qwen2.5 | candidate |
| 2 | Qwen3 | baseline |
| 3 | Qwen3 | candidate |
| 4 | Helium | baseline |
| 5 | Helium | candidate |

The new `history.parquet` has the prior vector in `baseline` and the
current vector in `candidate`. Replay it independently, including the
complete list of differences.

```sh
out=arc-run/verified-negative
.venv/bin/python scripts/certify_panel.py "$out/history.parquet" \
  --variant raw --differences "$out/differences.parquet" --output "$out/replay"
cmp "$out/history-proof-raw/Proof.lean" "$out/replay/Proof.lean"
```

[PatternMerge](../Arrow/PatternMerge.lean) builds an index within each
block and proves that merging blocks concatenates the ID lists at
each matching group. `PanelCase.changeAt` characterizes every pair of
question ID and slot in a changed group by inequality of its actual
choices. `PanelCase.differentChoices` counts changes directly from the
choice vectors. Here it proves exactly **two differences among 21,288
comparisons**, both in slot 1. The eight-slot case uses the same
theorems.

The adapter checks the ID, model, side, prior choice and current choice
in every row of `differences.parquet` against those vectors. It reads
the numerical matrix, index and count back from the terms given to
Nanoda. Nine theorem roots are replayed. The proof starts with numeric
slots. Mapping names to slots, joining the actual files and checking
the reference file's origin remain external. Use a trusted capture.

### Check a new delivery against the packed four-model run

After the [four-model replay](arc.md#when-four-models-agree-on-a-wrong-answer),
compare the original files with their packed projections in the opposite
model order.

```sh
.venv/bin/python scripts/arc_panel.py "$RUN/data" --models ibm he q3 qwen \
  --variants raw --workers 7 --batch-size 31 --verify-runs --certify \
  --against arc-run/four/questions.parquet --output arc-run/compare-four
```

This changes model positions by `[3, 2, 1, 0]` and moves 28,293 of
28,384 input rows in the simulated worker deliveries. The comparison
found **zero differences** in 28,384 choices and returned 0. Nanoda
replayed 2,525 declarations for the history proof. It checked the same
number in the three-model negative control above. Both end-to-end
commands ran with an 8 GiB virtual address space limit per process.

The two rows use [AI2 ARC test data and the published
measurement protocol](arc.md#evidence-and-scope). The derived data
and deliberately swapped labels follow the source [CC BY-SA
4.0](https://creativecommons.org/licenses/by-sa/4.0/) terms.

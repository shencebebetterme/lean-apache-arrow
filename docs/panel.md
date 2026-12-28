# Find decision changes across models

A worker can sort by prompt length, write batches as they finish or
repartition a model's output. A question should still be compared with
itself. `arrow-panel` joins a collection of model outputs to one answer
key and reports a transition for each question and model.

## Three questions, two models

```sh
lake build
.lake/build/bin/arrow-panel examples/panel.json
.lake/build/bin/arrow-panel --rows examples/panel.json
```

The [fixture](../examples/panel.json) uses integer answer labels. Its
answer key orders questions by IDs 12, 8, 3. The four prediction tables
can all use different physical orders.

| Question | Gold | Model A | Model B | Interpretation |
| ---: | ---: | --- | --- | --- |
| 12 | 1 | 1 → 2 | 2 → 1 | One loss and one gain. The number of correct models is unchanged. |
| 8 | 2 | 0 → 1 | 1 → 1 | Both models still miss. One changes its vote and now both give the same wrong answer. |
| 3 | 0 | 0 → 0 | 0 → 0 | Both remain correct. |

The total number of correct answers stays fixed despite three changed
votes. On ID 12 the errors even move between models. The same pattern
appears in the [measured ARC study](arc.md).

### Native interface

The executable reads a single JSON object from a file or standard input.
Its `gold` field is a [keyed table](keyed.md#snapshot-schema-and-result)
containing `ids` and `values`. Its `models` field is a nonempty array of
objects containing two such tables, `baseline` and `candidate`. Each
array may be an independent [Arrow buffer snapshot](protocol.md) with
arbitrary legal chunk boundaries, validity offsets and signed or unsigned
8/16/32/64-bit integers. All labels and IDs must be non-null. Every table
must contain exactly one entry for every ID on the answer key.

The default output contains counts only. `--rows` includes the complete
matrix in **gold ID order**, with each vector in **model order**. It
reveals the answer key and all choices. A complete audit exits 0 even if
choices change. Invalid input exits 2 without a partial matrix.

| Event | Exact condition |
| --- | --- |
| `retained` | Correct before and after |
| `missed` | Same incorrect choice before and after |
| `gain` | Incorrect to correct |
| `loss` | Correct to incorrect |
| `replacement` | One incorrect choice to a different incorrect choice |

Each question is counted once under `stable`, `mixed` or `all_changed`
according to how many models changed choice. `opposite` counts questions
with at least one gain and at least one loss. A question can be both
`opposite` and `mixed`. Unanimity measures agreement on the same choice,
which could be wrong. The fields `baseline_rows` and `candidate_rows` give
the source positions in each model table. Positions start at zero in the
concatenation of its visible chunks.

The `agreement` value classifies the two sets of choices.

| Agreement | Before | After |
| --- | --- | --- |
| `same_choice` | One choice | Same single choice |
| `new_choice` | One choice | Different single choice |
| `split` | One choice | Several choices |
| `converged` | Several choices | One choice |
| `neither` | Several choices | Several choices |

For example, `same_choice` can describe a shared error. A vote matrix can
also be `stable` and show `neither` if each model keeps its own answer.

### PyArrow

```python
import pyarrow as pa
from scripts.panel import Decisions, Track, check_panel

def table(ids, answers):
    return Decisions(pa.array(ids), pa.array(answers))

models = {
    "A": Track(table([8, 12, 3], [0, 1, 0]), table([3, 12, 8], [0, 2, 1])),
    "B": Track(table([12, 3, 8], [2, 0, 1]), table([12, 8, 3], [1, 1, 0])),
}
result = check_panel(table([12, 8, 3], [1, 2, 0]), models)
assert result["model_order"] == ["A", "B"]
assert result["lean"]["rows"][0]["events"] == ["loss", "gain"]
```

The [Python adapter](../scripts/panel.py) independently constructs ID
lookups and checks every position, choice and transition with
`pyarrow.compute.take`. The optional `save=Path(...)` writes a new private
snapshot. Keep the model order alongside it. A snapshot includes the raw
buffers, including hidden or out-of-window data.

## What Lean proves

* [Panel](../Arrow/Panel.lean) proves the join succeeds exactly under the
  shared ID contract for each model. `Exact.lookup` recovers the answer
  key entry and both original model entries at their reported positions.
  `Exact.permutations` proves that every row in each file appears once.
  `Exact.common` proves that each vote in a row refers to the same ID and
  answer.
* [Migration](../Arrow/Migration.lean) characterizes all five transitions,
  mixed changes, unanimity and opposing changes. `Exact.opposite_disagrees`
  proves that gains and losses on the same question imply disagreement
  both before and after. `new_choice_all` shows that a move from one
  unanimous choice to another changes every vote.
* [PanelOrder](../Arrow/PanelOrder.lean) proves under `Exact.invariant` that
  independently rearranging any complete tables while preserving their
  ID/choice pairs preserves the entire logical matrix. The answer key and
  model order must remain fixed. Physical positions may change.
* [Delivery](../Arrow/Delivery.lean) derives this condition from splitting
  the ID and prediction columns into paired views, permuting the pieces
  and concatenating the resulting chunks. `coverage` includes the last
  remainder. `storage` preserves the underlying buffers through every
  split. [DeliveryOrder](../Arrow/DeliveryOrder.lean) proves the stronger
  end-to-end result `DeliveredTracks.join_eq`. Reordering intact slices
  independently across all models and runs preserves the entire optional
  logical matrix, including rejection of null, duplicate or mismatched IDs.
  It requires rectangular input tables, with each ID and prediction
  column pair of equal length.
* [ModelOrder](../Arrow/ModelOrder.lean) proves `named_delivery` for
  [runs that also reorder models](arc-drift.md). If each model name
  travels with its baseline and candidate, all named choices and the
  per-question outcomes are preserved.
* [PanelReplay](../Arrow/PanelReplay.lean) checks [concrete ARC
  certificates](arc.md#what-the-certificate-checks) with actual input
  choices and reported outcomes. [Patterns](../Arrow/Patterns.lean) proves
  the exact list of question IDs for every combination of transitions,
  including an empty result for every absent combination.
* [Consensus](../Arrow/Consensus.lean) proves that a newly unanimous
  error can be found either from the choices or by filtering the
  agreement categories. [ConsensusOrder](../Arrow/ConsensusOrder.lean)
  proves that this [release check](arc.md#reject-new-unanimous-errors)
  is independent of the named model order and worker batch order.

The universal proofs start at validated Arrow views. They apply to any
finite number of models and inputs. They do not establish that a model
produced its labels or that the labels are a ground truth. Parsing,
file decoding, native code generation and the Python adapter are outside
the Lean kernel. `python3 scripts/replay.py` independently checks the
library with Nanoda. [Exhaustive small tests](../tests/test_panel.py)
cover the 243 assignments of five ternary labels across two models and
one gold answer. [PyArrow tests](../tests/panel_diff.py) cover sliced
columns, wide unsigned IDs, independently shuffled model tables and
rejected inputs.

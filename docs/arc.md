# Did a CPU change help one model and hurt another on the same question?

[Lean Quantization](https://github.com/shencebebetterme/lean-quantization/tree/d36761fef78c6ed8c7ab9171b4605f38dc5f7e22/examples/arc)
records the outcomes of an exact U8 recode and a direct AVX2 path on the
same quantized weights. Join the exported choices of Qwen2.5 and Qwen3
by question. A single accuracy number hides the following changes.

| ARC-Challenge row | Qwen2.5 | Qwen3 | Observation |
| ---: | --- | --- | --- |
| 0 | B → A | C → A | Both end up choosing the same wrong answer. |
| 2 | C → A | A → A | Only one model changes. |
| 11 | A → D | D → A | The correct choice is A. Who got it right changes. |
| 29 | B → D | B → D | Both were correct. Both change to the same wrong answer. |

Each entry compares a model with itself. Letters are zero-based choices
displayed from A in the evaluator's forced-letter protocol. These are
observations on the captured paths and questions. Different runtimes,
prompts or answer scoring rules may give different results.

## Replay without weights

The [small synthetic fixture](panel.md#three-questions-two-models) needs
only Lean. For measured data, use sibling checkouts of this repository
and Lean Quantization. The Python adapter reads the two 156,112-byte
files and the associated proof index. It needs no inference runtime.

```sh
lake build
python3 -m venv .venv
.venv/bin/python -m pip install --only-binary=:all: -r requirements-duckdb.txt
.venv/bin/python scripts/arc_panel.py ../lean-quantization/examples/arc/evidence \
  --records --models qwen q3 --certify --output arc-run
```

Inspect the combinations on individual questions with DuckDB.

```sh
.venv/bin/python - <<'PY'
import duckdb
duckdb.sql("""
  SELECT sample_id, split, "row", gold, baseline, candidate, events
  FROM 'arc-run/questions.parquet'
  WHERE variant = 'raw' AND opposite
  ORDER BY sample_id LIMIT 3
""").show()
duckdb.sql("""
  SELECT events, questions, first_id
  FROM 'arc-run/patterns.parquet'
  ORDER BY questions DESC LIMIT 5
""").show()
PY
```

Both splits contain a row 0. A join on the local row alone produces
**5,892 pairs** for 3,548 questions. The checked join requires exactly
one row per question in every file.

| Compared models | Questions | No changes | Some change | All change | Both gains and losses |
| --- | ---: | ---: | ---: | ---: | ---: |
| Qwen2.5 and Qwen3 | 3,548 | 506 | 1,846 | 1,196 | 222 |

The last column can overlap the previous categories. On 191 questions
both models agree and keep the same choice. On 99 they move together to
a new choice. They split on 679, converge on 705 and disagree on both
paths on 1,874. All 25 possible pairs of [transition kinds](panel.md)
occur. The two original Parquet runs and a reconstruction from their
packed records produced **byte-identical normalized Lean proofs** with
different worker row numbers.

## Two identical vote changes with opposite effects

Add Helium with `--models qwen q3 he`. The only two questions where the
three models begin unanimous and switch to another unanimous choice have
exactly the same vote vectors. The results are opposite.

| Split | Local row | Sample ID | Correct | Before | After | Consequence |
| --- | ---: | ---: | --- | --- | --- | --- |
| Challenge | 232 | 232 | A | A, A, A | B, B, B | Three losses |
| Easy | 664 | 1,836 | B | A, A, A | B, B, B | Three gains |

Across these two questions every model retains one correct answer.
An agreement check also passes. Both checks hide the individual changes.

The [two-row example](../examples/ArcAgreement.lean) runs without Python,
model files, or a sibling checkout.

```sh
lake build
.lake/build/bin/arrow-panel --rows examples/arc-agreement.json
lake env lean -DwarningAsError=true examples/ArcAgreement.lean
```

The [snapshot](../examples/arc-agreement.json) and Lean example use
unsigned 16-bit IDs, unsigned 8-bit labels, one hidden slot and
validity byte `06`. The labels are measured. The worker deliveries
independently reverse some tables through one-row slices.
`ArcAgreement.physical` computes the join from bytes and recovers both
input positions for each of the six comparisons. `unchanged_scores`
proves that every model gets exactly one answer right on each path
even though all choices switch between unanimous answers. The
[regression test](../tests/arc_diff.py) regenerates the same buffers
in PyArrow and replays all four theorems with Nanoda.

Of 3,548 questions, exactly 363 have no flips, 1,428 have one, 1,419 have
two and 338 have three. The number of unanimous decisions drops from
352 to 242. At least one gain and one loss occur on 389 questions. On
250 of those a third model keeps its own answer.

To recover all 62 IDs where Qwen2.5 lost the correct choice, Qwen3
gained it and Helium remained correct, project one combination of the
125 observed patterns.

```sh
.venv/bin/python scripts/arc_panel.py ../lean-quantization/examples/arc/evidence \
  --records --models qwen q3 he --certify --output arc-run/three
.venv/bin/python - <<'PY'
import duckdb
row = duckdb.execute("""
  SELECT questions, sample_ids
  FROM 'arc-run/three/patterns.parquet'
  WHERE events = ['loss', 'gain', 'retained']
""").fetchone()
assert row[0] == len(row[1]) == 62 and row[1][:3] == [11, 17, 77]
PY
```

## When four models agree on a wrong answer

Suppose a service sends a question to a human when its models disagree.
On ARC-Challenge row 23 the correct choice is C. The four choices
change from **C, D, A, A** to **A, A, A, A**. An agreement rule would
now let this incorrect answer pass. Granite, the fourth model, keeps
every one of its choices in this experiment.

| Four models, 3,548 questions | Count |
| --- | ---: |
| Unanimous on both paths, same answer | 40 |
| Unanimous on both paths, new answer | 0 |
| Unanimous before, disagreement after | 185 |
| Disagreement before, unanimous after | 82 |
| Disagreement on both paths | 3,241 |

All four models agree on 225 questions before the change and 122 after.
Of the 82 newly unanimous answers, **23 are wrong**. Eleven come from
Challenge and twelve from Easy. This query recovers their IDs.

```sh
.venv/bin/python scripts/arc_panel.py ../lean-quantization/examples/arc/evidence \
  --records --models qwen q3 he ibm --certify --output arc-run/four
.venv/bin/python - <<'PY'
import duckdb
rows = duckdb.execute("""
  SELECT sample_id, gold, baseline, candidate
  FROM 'arc-run/four/questions.parquet'
  WHERE agreement = 'converged' AND candidate[1] <> gold
  ORDER BY sample_id
""").fetchall()
assert len(rows) == 23
assert rows[0] == (23, 2, [2, 3, 0, 0], [0, 0, 0, 0])
PY
```

Exactly 3,185 questions have some changed and some unchanged models.
On 389 of these, one model improves as another worsens. There are
328 questions with one gain and one loss, 38 with one gain and two
losses, and 23 with two gains and one loss. Those last 23 are separate
from the 23 wrong unanimous answers. Opposing changes imply disagreement.
The four models exhibit 245 distinct ordered combinations of events.

Run the same audit on the original evaluator outputs, with stock as a
control. Use the same model sequence for a direct proof comparison.

```sh
.venv/bin/python scripts/arc_panel.py "$RUN/data" --models qwen q3 he ibm \
  --variants raw stock --verify-runs --require-stable stock --certify \
  --output arc-run/original
cmp arc-run/four/proof-raw/Proof.lean arc-run/original/proof-raw/Proof.lean
```

All 14,192 stock choices matched their recoded counterparts. The raw
comparison produced byte-identical Lean source from packed records and
original exports. Its SHA-256 was
`f6741da4167aeba6c40f97cd8586a8fca80dd2e9ea3b9e4c5e6109ba5a221ba5`.
Nanoda replayed 1,223 declarations per comparison. Changing the physical
batch sizes and worker counts preserved every logical field and original
file position in the twelve input tables.

| Queues | Batch limit | Input rows moved out of 42,576 | Views with nonzero offsets | ID and label views checked |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 128 | 0 | 0 | 672 |
| 3 | 61 | 42,208 | 660 | 1,992 |
| 7 | 31 | 42,455 | 1,320 | 3,312 |

### Reject new unanimous errors

To guard an agreement-based review rule on a labeled evaluation set, name
the candidate paths that must introduce no new shared mistakes.

```sh
.venv/bin/python scripts/arc_panel.py ../lean-quantization/examples/arc/evidence \
  --records --models qwen q3 he ibm --reject-new-wrong-consensus raw \
  --certify --output arc-run/guard
# Expected exit 1. The complete proof is retained.
```

The rule fires exactly when every candidate model chooses the same wrong
answer and at least one baseline choice differs from that answer. It
catches both a newly unanimous error and a unanimous move to a different
wrong answer. An old shared error carried over unchanged passes this
particular check. Ground truth must be supplied.

The report's `variants.raw.new_wrong_consensus` gives `questions = 23`
and `first_id = 23`. All 23 in the four-model experiment arise from
previous disagreement. With just the first three models, 92 arise from
disagreement and one from a unanimous change on Challenge row 232. The
four-model stock control has zero.

For the exact IDs in any run, use this query.

```sql
SELECT sample_id, gold, baseline, candidate
FROM 'arc-run/guard/questions.parquet'
WHERE variant = 'raw' AND agreement IN ('new_choice', 'converged')
  AND NOT list_contains(candidate, gold)
ORDER BY sample_id
```

The audit compares that classification to a separate test of the
choice vectors. [Consensus](../Arrow/Consensus.lean) proves the exact
criterion from the decisions themselves. With `--certify`, four
additional roots check all affected IDs in order, their count and two
equivalent membership criteria for any ID. `riskAt` uses the actual
choices. `riskByAgreement` uses the agreement categories and absence
of the correct label, as in the query above. The export reader verifies
the list and count in the same stream that Nanoda replays.
[ConsensusOrder](../Arrow/ConsensusOrder.lean) proves that permuting
the named models and independently delivering paired ID and prediction
slices preserves this check on every successfully joined question.

```sh
.venv/bin/python scripts/certify_panel.py arc-run/guard/questions.parquet \
  --variant raw --patterns arc-run/guard/patterns.parquet --consensus \
  --output arc-run/guard/replay
cmp arc-run/guard/proof-raw/Proof.lean arc-run/guard/replay/Proof.lean
```

Standalone certification exits 0 when the proof succeeds, including
when it proves the existence of errors. The release check in
`arc_panel.py` signals those errors with exit 1.

Use [the rollback analysis](rollout.md) to check every combination of
whole model columns. Restoring a single model can make a new group
of wrong answers unanimous.

## Check actual Parquet exports

Pass the output root of the ARC evaluator in Lean Quantization. Use a
new directory for every audit.

```sh
.venv/bin/python scripts/arc_panel.py "$RUN/data" --models qwen q3 \
  --baseline recode --variants raw stock --verify-runs --require-stable stock \
  --jobs 4 --workers 3 --batch-size 61 --output arc-run/exports
```

* Each `MODEL/PATH/decisions.parquet` contains non-null integer
  `sample_id`, `row`, `choices`, `gold`, `prediction` and UTF-8 string
  `split`. Choices number from zero with three to five options. The split
  and row must identify the same sample ID in every model. All files
  must agree on the split, local row, number of options and gold label.
* The default checks all 1,172 ARC-Challenge and 2,376 ARC-Easy test
  questions. `--subset` allows a shared smaller set. The two tables of
  each model and all other models must still cover precisely that set.
* `--verify-runs` checks each `summary.json` against the prediction digest
  reconstructed in split and row order, the split counts and the number
  of correct predictions per split. It requires zero-based contiguous
  evaluator IDs in that order and a common protocol. The prompt, tokenizer,
  answer token IDs and optimization setting must match within a model.
* `--jobs` controls the pool of concurrent file readers and DuckDB's
  thread budget. `--workers` simulates delivery queues with a different
  phase for each table. Set it to 1 to keep file order. Reordering is
  deterministic so a failure can be reproduced.
* [`--against PRIOR/questions.parquet`](arc-drift.md) also compares both
  sets of choices with an earlier run by question and model name. Model
  columns and input files can arrive in different orders. With `--certify`
  each comparison gets a second proof covering every historical difference.
* `--require-stable` names candidate paths that must preserve **every**
  choice. Exit 0 indicates a completed audit, 1 a failed comparison
  with a complete result, 2 invalid input, an internal disagreement
  or a failed proof. A measured change is allowed by default.

On the six measured Parquet files in this example, each had 28 row groups.
Splitting them into batches of at most 61 rows yielded 498 Arrow views,
330 with nonzero offsets. The adapter checked 996 ID and prediction buffer
views and moved 21,104 of 21,288 input rows in the simulated deliveries.
For question 11, the worker positions in the two baseline tables were
11 and 173. In the candidate tables they were 173 and 1,851. The matched
file position was 11 in every table. All stock choices matched the two
recoded runs on this host.

### Three independent comparisons

1. [PyArrow](../scripts/arc_panel.py) reads every Parquet row group. It
   checks the ID and prediction buffer addresses and sizes across slicing
   and checks offsets and lengths during chunk reassembly. Decoding the
   files, gathering by ID and serializing snapshots may allocate memory.
2. [DuckDB](../scripts/arc_panel.sql) reads the original files independently
   with file row numbers. The SQL computes every per-model transition,
   both kinds of unanimity and all mixed and opposing results.
3. [Lean](panel.md#what-lean-proves) sees the worker deliveries as raw
   integer Arrow buffers. Every original position and every vote must agree
   with PyArrow's independent ID lookup and `take`. Following those worker
   positions back to file rows must also recover DuckDB's exact result.

The output retains `report.json`, one private buffer snapshot per variant,
`questions.parquet` with vectors in `--models` order and
`patterns.parquet` with each ordered event combination, all matching
`sample_ids` in ascending order, their count and their minimum as
`first_id`. Raw snapshots can contain hidden data.
Use a private directory. Without `--output`, only the JSON report is kept
on standard output.

## What the certificate checks

Add `--certify` to replay every variant. To replay just one question matrix
after the audit, use the standalone command.

```sh
.venv/bin/python scripts/certify_panel.py arc-run/questions.parquet \
  --variant raw --patterns arc-run/patterns.parquet --output arc-run/recheck
cmp arc-run/proof-raw/Proof.lean arc-run/recheck/Proof.lean
```

[PanelReplay](../Arrow/PanelReplay.lean) checks ordered unique IDs, the
number of models, each choice bound, all labels, each transition, the
number of flips and the joint outcomes. Its nine counts cover unchanged,
mixed, all changed, opposing results and the five agreement categories.
The [generator](../scripts/certify_panel.py) sorts by sample ID, checks
blocks of 64 with `decide +kernel` and joins them using `Verified.concat`.
An ID repeated across a block boundary fails.
[AgreementCounts](../Arrow/AgreementCounts.lean) proves two partitions
for every nonempty set of models. The three change categories sum to the
number of questions, as do the five agreement categories. Opposing changes
can only occur with disagreement on both paths.

[Patterns](../Arrow/Patterns.lean) proves one statement for every possible
sequence of model events. `PanelCase.patternIds` equates the exact ID list
in each group with selecting the questions by the actual transitions.
An absent pattern must select no IDs. The tree visits one model at a
time and stops at empty branches. The [CI case](../tests/arc_diff.py)
exercises all 625 combinations of four models. The standalone command
derives groups from the matrix and checks the external table when
`--patterns` is supplied. The main audit always checks both tables.

Seven roots are replayed by Lean's checker and Nanoda. The
[export reader](../scripts/panel_export.py) reads the actual declaration
terms, checks all normalized data, totals and grouped IDs against Parquet
and feeds the same stream to Nanoda. A proof about a different wrong
answer fails even if every count and transition is the same. Exchanging
IDs between groups fails even if all group sizes stay fixed.

This proof starts at the normalized matrix. Model and path names, split
names, file and worker locations, buffer addresses and prompt metadata
are checked externally. The [general delivery theorem](../Arrow/DeliveryOrder.lean)
preserves the logical join or rejection under arbitrary paired worker
permutations. Full-dataset proofs are independent of the physical layout.
The two-row example separately checks its exact physical layout.

### Evidence and scope

With `--records`, [the adapter](../scripts/arc_records.py) projects the
first four bytes of each 44-byte record into columns for the option count,
gold, recoded winner and direct winner. It reconstructs IDs in test order,
Challenge first. It varies physical row group sizes across files. When
`proofs.json` is present it checks the full record digests and absolute
changed-position digests against all three section reports for each
model. `--verify-runs` additionally requires full `MODEL.json` reports
including the source corpus digests and option counts. A bare `.bin`
without either sidecar is treated as supplied choices. Check the
`record_files` fields for which evidence was read.

Lean Quantization checks the original binary32 scores and first winning
positions. To replay that proof independently, run its
[`examples/arc/prove.py`](https://github.com/shencebebetterme/lean-quantization/blob/d36761fef78c6ed8c7ab9171b4605f38dc5f7e22/examples/arc/prove.py)
on each packed file from that repository. Arrow leaves the 40 score
bytes opaque. Neither step certifies the model execution, tokenization,
the truth of the supplied gold labels or the Parquet readers.

This study uses [AI2 ARC](https://huggingface.co/datasets/allenai/ai2_arc/tree/210d026faf9955653af8916fad021475a3f00453)
by the Allen Institute for AI, [Clark et al., 2018](https://arxiv.org/abs/1803.05457).
The derived examples above, including the data in
`examples/arc-agreement.json` and `examples/ArcAgreement.lean`, preserve
the test IDs, use zero-based labels, and pair the measured predictions
under simulated worker orders. They follow the source
[CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/) terms.
No question text, model weights or dataset files are included here.

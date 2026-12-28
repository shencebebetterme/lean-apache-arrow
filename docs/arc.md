# Did a CPU change help one model and hurt another on the same question?

[Lean Quantization](https://github.com/shencebebetterme/lean-quantization/tree/24a877c4b0ec278cf0fa0788ad68c2ddeb43d8a8/examples/arc)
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
* `--require-stable` names candidate paths that must preserve **every**
  choice. Exit 0 indicates a completed audit, 1 a violated stability
  requirement with a complete result, 2 invalid input or a failed
  comparison or proof. A measured change is allowed by default.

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
`patterns.parquet` with counts of joint events. The latter uses the
minimum sample ID as `first_id`. Raw snapshots can contain hidden data.
Use a private directory. Without `--output`, only the JSON report is kept
on standard output.

## What the certificate checks

Add `--certify` to replay every variant. To replay just one question matrix
after the audit, use the standalone command.

```sh
.venv/bin/python scripts/certify_panel.py arc-run/questions.parquet \
  --variant raw --output arc-run/recheck
cmp arc-run/proof-raw/Proof.lean arc-run/recheck/Proof.lean
```

[PanelReplay](../Arrow/PanelReplay.lean) checks ordered unique IDs, the
number of models, each choice bound, all labels, each transition, the
number of flips and the joint outcomes. Its nine counts cover unchanged,
mixed, all changed, opposing results and the five agreement categories.
The [generator](../scripts/certify_panel.py) sorts by sample ID, checks
blocks of 64 with `decide +kernel` and joins them using `Verified.concat`.
An ID repeated across a block boundary fails. Five roots are replayed by
Lean's checker and Nanoda. The [export reader](../scripts/panel_export.py)
reads the actual declaration terms, checks all normalized data and totals
against Parquet and feeds the same stream to Nanoda. A proof about a
different wrong answer fails even if every count and transition is the same.

This proof starts at the normalized matrix. Model and path names, split
names, file and worker locations, buffer addresses and prompt metadata
are checked externally. The [general delivery theorem](../Arrow/Delivery.lean)
relates a valid paired slicing and reassembly to the logical join for
arbitrary worker permutations. The concrete proof is independent of
the physical layout.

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
[`examples/arc/prove.py`](https://github.com/shencebebetterme/lean-quantization/blob/24a877c4b0ec278cf0fa0788ad68c2ddeb43d8a8/examples/arc/prove.py)
on each packed file from that repository. Arrow leaves the 40 score
bytes opaque. Neither step certifies the model execution, tokenization,
the truth of the supplied gold labels or the Parquet readers.

This study uses [AI2 ARC](https://huggingface.co/datasets/allenai/ai2_arc/tree/210d026faf9955653af8916fad021475a3f00453)
by the Allen Institute for AI, [Clark et al., 2018](https://arxiv.org/abs/1803.05457).
The derived examples above preserve row order, use zero-based label
indices, and pair the measured predictions. They follow the source
[CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/) terms.
No question text, model weights or dataset files are included here.

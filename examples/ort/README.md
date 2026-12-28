# Can a single-model fix make the panel agree on a new error?

**Yes.** On ARC-Challenge question 746 the correct answer is B.
The reference choices are D, D, A, B in model order Qwen2.5, Qwen3,
Helium and Granite. Default optimization changes them to B, D, D, D.
Restoring only Qwen's reference answer gives **D, D, D, D**. A service
that accepts unanimous answers would skip a review on this question.

## Replay without model weights

From the repository root, run the following commands in a fresh directory
for outputs. All row numbers and choice indices start at zero.

```sh
lake build
python3 -m venv .venv
.venv/bin/python -m pip install --only-binary=:all: -r requirements-duckdb.txt
.venv/bin/python scripts/ort_panel.py --require-stable joint --certify --output arc-run
.venv/bin/python scripts/ort_panel.py --reject-new-wrong-consensus qwen-only
# Expected exit 1 on the second audit. The first returns 0.
```

Without flags the command reports all outcomes. The two checks can
name any of `default`, `qwen-only` and `joint`. A failed comparison
returns 1 with its results. Invalid input or a failed proof returns 2.

The reference disables ORT graph optimizations for each stock INT8
model. These are nine measured columns from the [ARC evaluator](https://github.com/shencebebetterme/lean-quantization/blob/3d6e65d527f27048e3d7c86fc6d332a6b8ab0995/examples/arc/evaluate.py)
on the same AMD EPYC 9654 CPU, ONNX Runtime 1.24.4, four threads and
the plain-v1 forced-letter protocol. The combinations below are formed
by selecting measured columns. They assume independent model execution.

| Deployment | Changed choices out of 14,192 | Questions with changes | New unanimous errors |
| --- | ---: | ---: | ---: |
| All four on default graph optimization | 3,870 | 2,670 | 23 |
| Only Qwen disables two fusions | 2,010 | 1,713 | 11 |
| Qwen disables both, Helium and Granite use reference, Qwen3 keeps default | 0 | 0 | 0 |

Qwen disables `DivMulFusion` and `MatMulScaleFusion` in the last two
rows. Its 3,548 choices equal the reference. See the [separate pass
experiment](https://github.com/shencebebetterme/lean-quantization/blob/3d6e65d527f27048e3d7c86fc6d332a6b8ab0995/examples/arc/PASSES.md)
for the numerical evidence. The Qwen-only change removes 20 of the 23
new shared mistakes, retains 3 and creates 8 others. The default and
Qwen-only error lists intersect at IDs 860, 2676 and 3529.

| Default vs reference | Changed | Gains | Losses | Different wrong choice |
| --- | ---: | ---: | ---: | ---: |
| Qwen2.5 | 1,860 | 546 | 550 | 764 |
| Qwen3 | 0 | 0 | 0 | 0 |
| Helium | 1,024 | 307 | 327 | 390 |
| Granite | 986 | 338 | 351 | 297 |

## One configuration for the entire evaluation

The [policy check](../../docs/rollout.md) fixes the criterion before
the search. A new unanimous error means all candidate models select
one wrong answer and at least one original choice differs. A baseline
mistake repeated unchanged passes. In particular the reference itself
has 31 unanimous errors.

The cost counts models restored to their reference choices. Every
model uses one configuration for all requests. Of 16 subsets, only
masks 13 and 15 pass. With bit zero for Qwen2.5, the unique minimum
set is **Qwen2.5, Helium and Granite**. Three questions explain why
each is needed. The indicated model is the sole changed vote and all
other votes already equal its new wrong choice.

| ARC ID | Gold | Changed model | Reference | Default |
| ---: | --- | --- | --- | --- |
| 522 | C | Qwen2.5 | A, B, B, B | B, B, B, B |
| 860 | C | Granite | A, A, A, B | A, A, A, A |
| 2676 | A | Helium | D, D, A, D | D, D, D, D |

The objective concerns these measured labels. It gives no guarantee
about answer accuracy on other data or about speed. No per-question
routing or search for the most correct panel is involved.

```sh
.venv/bin/python - <<'PY'
import duckdb
duckdb.sql("""
  SELECT mask, restore, changed_choices, new_wrong, affected_ids
  FROM 'arc-run/rollout/policies.parquet' ORDER BY mask
""").show()
PY
.venv/bin/python scripts/rollout.py arc-run/panel/questions.parquet \
  --variant default --substitute qwen qwen-only --check qwen he ibm \
  --certify --output arc-run/replay
cmp arc-run/rollout/proof/Proof.lean arc-run/replay/proof/Proof.lean
```

## Evidence and verification boundary

[choices.parquet](choices.parquet) contains 3,548 rows in test order,
1,172 ARC-Challenge then 2,376 ARC-Easy. Each model has `_off` and
`_default` columns. `qwen_two_off` is the extra measurement. Cast any
prediction column to little-endian signed 32-bit integers to reproduce
its `predicted.i32` bytes. [manifest.json](manifest.json) records
source digests and summaries. It covers the model protobufs, prompts,
tokenizers, selected scores, full-logit digests and answer vectors.
Some earlier runs recorded only the model protobuf digest, without
separate external weight hashes. Treat the summaries as supplied data.

For original capture directories, use the output trees of the evaluator.
The first two arguments contain `MODEL/stock`. The third is the Qwen
folder itself.

```sh
.venv/bin/python scripts/ort_panel.py --capture "$OFF" "$DEFAULT" "$TWO_OFF" \
  --workers 7 --batch-size 31 --certify --output arc-run/original
cmp arc-run/rollout/proof/Proof.lean arc-run/original/rollout/proof/Proof.lean
```

Capture mode verifies the IDs, widths, gold labels, protocol, settings,
prediction files, selected score digests and split totals. It writes a
fresh archive to `evidence/`. Packed replay reconstructs the nine
columns with changed row orders and row groups. Both modes run the
[Arrow, DuckDB and Lean checks](../../docs/arc.md#three-independent-comparisons).
The output retains private inputs, snapshots and per-question tables.

The two routes produced byte-identical policy tables and proof source.
The measured proof SHA-256 was
`b9893f77d6addad4c6366aebd237959f62d42646f06657d2dd0e8e56042cbbab`.
Nanoda replayed 22 roots and 2,624 declarations. The proof checks
every normalized answer, the ninth column by ID, the exact error IDs
for every plan, all passing plans and all minima. The reader binds
those results to the same terms given to Nanoda. Input capture,
model execution, source identities, parsing and descriptive counts
remain external. A changed Qwen substitution is audited separately.

### Attribution

The archive derives its gold labels and option counts from the
[AI2 Reasoning Challenge](https://huggingface.co/datasets/allenai/ai2_arc/blob/210d026faf9955653af8916fad021475a3f00453/README.md)
by the Allen Institute for AI, [Clark et al., 2018](https://arxiv.org/abs/1803.05457).
The derived data uses zero-based labels and adds measured predictions.
It follows the source [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/)
terms. No question text, weights or vocabulary tensors are included.

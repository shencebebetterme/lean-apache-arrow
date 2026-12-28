# Which models must change configuration?

A service that accepts unanimous answers may see a new shared mistake
after one or more model configurations change. Switching one model back
can remove an error on one request and make a different error unanimous
on another. Test the entire proposed deployment.

Start with a labeled question matrix from [the model audit](arc.md).
The [ORT case](../examples/ort/README.md) includes the nine measured
answer columns in this repository.
Each model contributes two choices per question. A plan restores the
baseline configuration for a subset of the models. Every other model
keeps the candidate configuration. **One plan applies to all questions.**

```sh
.venv/bin/python scripts/rollout.py arc-run/four/questions.parquet \
  --variant raw --output arc-run/rollout --certify
```

The objective is fixed before comparing the answers. Count how many
model configurations must be restored to remove every new unanimous
error. A question is flagged when all deployed models pick the same
wrong answer and at least one baseline model picked something else.
An existing unanimous error repeated unchanged passes this check. The
criterion says nothing about the quality of a different request stream.

* `policies.parquet` gives each tested set of `slots`, the names in
  `restore`, the number of changed questions and individual choices,
  the number of unanimous questions and every `affected_ids` list.
  The mask assigns bit zero to the first model.
* `report.json` gives every passing set and every tied minimum. The
  empty list is a valid plan. `minimum_models` is a list of lists.
* To check a particular plan in CI, add `--check qwen he` or another
  list of model names. A bare `--check` tests the candidate configuration
  for all models. This flag exits 1 if that plan introduces any new
  unanimous error. Without the flag, a complete analysis exits 0. Invalid
  inputs and failed proofs exit 2. Use a new directory for each output.
* `--substitute MODEL VARIANT` checks a third measured configuration
  against one reference column by question ID. All other models in
  that variant must keep their candidate answers. With `--certify`,
  [Substitution](../Arrow/Substitution.lean) checks every measured pair
  and the complete ordered ID list.

The input must have one to eight distinct, consistently ordered models,
unique nonnegative signed 64-bit IDs and integer labels in range for
questions with three to five options. The Python tool caps the number
of models because each additional model doubles the search. The
[DuckDB query](../scripts/rollout.sql) and Python evaluator independently
calculate every plan. The observed choices must be reusable across
these configurations. If switching one model affects the inputs or
execution of another, collect and check the actual combined deployment.

## What the proof establishes

[Rollout](../Arrow/Rollout.lean) gives a policy semantics for any finite
number of models. For each slot it takes either the baseline or candidate
choice. `default_ids` proves that the empty plan recovers the existing
[consensus check](arc.md#reject-new-unanimous-errors).

A single filter discards questions where a new unanimous error cannot
occur under any policy. For a hit, a wrong label must be available at
every model and some model must have switched to that label. The
`filter_ids` theorem shows that filtering this way preserves the exact
ordered ID list for every plan.

The [generated proof](../scripts/rollout_proof.py) checks the original
aligned matrix and the following properties.

* `RolloutCase.allChoices` and `affected` prove complete ordered lists and
  an exact membership test for any plan and any question ID.
* `gate` identifies every plan with zero new unanimous errors.
* `optimum` characterizes membership in the list of minimum plans by a
  universal comparison with **every** passing plan. Cost is the number
  of distinct in-range slots restored. `normalize` erases duplicates and
  orders these slots. The CLI rejects duplicate and unknown names.
* `unguarded` relates the default deployment to the original panel's
  error IDs.

The reader reconstructs the normalized choices, ordered policy table,
all passing sets and all minima from the very declarations replayed by
Nanoda. Extra descriptive columns such as the total number of changed
choices are compared outside the kernel. Mapping model names to slots,
reading Parquet, obtaining predictions and validating labels remain
external. The result applies to the supplied labels and measurements.
It does not establish an improvement in answer accuracy, latency or
future behavior.

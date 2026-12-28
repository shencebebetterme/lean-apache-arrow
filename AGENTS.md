# Local validation

Validate changes locally before committing. Stage only task-related files, then commit and push normally.

Run `scripts/check.sh --pyarrow` with the dependencies in `requirements-inference.txt`. For Lean proof changes, also run `python3 scripts/replay.py` after building. For documentation or workflow-only changes, check the affected files locally.

Keep GitHub Actions manual-only (`workflow_dispatch`). Only launch a remote run when the user explicitly requests it.

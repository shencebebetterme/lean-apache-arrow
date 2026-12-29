#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
pyarrow=0
for arg in "$@"; do
    case "$arg" in
        --pyarrow) pyarrow=1 ;;
        *) printf 'Usage: %s [--pyarrow]\n' "$0" >&2; exit 2 ;;
    esac
done
if [[ -z "${PYTHON:-}" ]]; then
    PYTHON=python3
    if [[ -x .venv/bin/python ]]; then PYTHON=.venv/bin/python; fi
fi

lake build
lake env lean -DwarningAsError=true tests/Examples.lean
lake env lean -DwarningAsError=true tests/Audit.lean
lake env leanchecker --verbose Arrow
"$PYTHON" tests/test_cli.py
"$PYTHON" tests/test_certificates.py
"$PYTHON" tests/test_keyed.py
"$PYTHON" tests/test_tokens.py
"$PYTHON" tests/test_batches.py
"$PYTHON" tests/test_panel.py
"$PYTHON" tests/test_nested.py

if (( pyarrow )); then
    "$PYTHON" tests/pyarrow_diff.py
    "$PYTHON" tests/dictionary_diff.py
    "$PYTHON" tests/keyed_diff.py
    "$PYTHON" tests/tokens_diff.py
    "$PYTHON" tests/batches_diff.py
    "$PYTHON" tests/panel_diff.py
    "$PYTHON" tests/nested_diff.py
    "$PYTHON" tests/keyed_replay.py
    "$PYTHON" scripts/dictionary_demo.py
fi

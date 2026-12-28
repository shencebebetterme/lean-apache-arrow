"""Check independent Arrow decision tables against one shared answer key."""

from __future__ import annotations

import json
import subprocess
from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import Path

import pyarrow as pa
import pyarrow.compute as pc

if __package__:
    from . import audit, keyed
else:
    import audit
    import keyed

Vector = pa.Array | pa.ChunkedArray
EXE = audit.ROOT / ".lake/build/bin/arrow-panel"


@dataclass(frozen=True)
class Decisions:
    ids: Vector
    values: Vector


@dataclass(frozen=True)
class Track:
    baseline: Decisions
    candidate: Decisions


def _positions(table: Decisions, name: str) -> dict[int, int]:
    if not all(pa.types.is_integer(v.type) for v in (table.ids, table.values)):
        raise ValueError(f"{name}: expected integer IDs and decisions")
    if len(table.ids) != len(table.values) or table.ids.null_count or table.values.null_count:
        raise ValueError(f"{name}: expected a non-null ID and decision in every row")
    positions, duplicates = keyed._positions(table.ids.to_pylist())
    if duplicates:
        raise ValueError(f"{name}: duplicate ID at row {duplicates['row']}")
    return positions


def _align(keys: list[int], table: Decisions, name: str):
    positions = _positions(table, name)
    if len(keys) != len(positions) or not all(k in positions for k in keys):
        raise ValueError(f"{name}: incomplete or unexpected IDs")
    rows = [positions[k] for k in keys]
    indices = pa.array(rows, type=pa.int64())
    if pc.take(table.ids, indices).to_pylist() != keys:
        raise ValueError(f"{name}: the take operation did not restore the answer key")
    return rows, pc.take(table.values, indices).to_pylist()


def _event(gold, before, after):
    if before == after:
        return "retained" if before == gold else "missed"
    if before == gold:
        return "loss"
    return "gain" if after == gold else "replacement"


def _reference(gold: Decisions, models: Mapping[str, Track]):
    keys = list(_positions(gold, "gold"))
    left = [_align(keys, model.baseline, name + ".baseline") for name, model in models.items()]
    right = [_align(keys, model.candidate, name + ".candidate") for name, model in models.items()]
    rows = []
    for i, (key, correct) in enumerate(zip(keys, gold.values.to_pylist(), strict=True)):
        before, after = ([values[i] for _, values in tables] for tables in (left, right))
        kinds = [_event(correct, a, b) for a, b in zip(before, after, strict=True)]
        diff = sum(a != b for a, b in zip(before, after, strict=True))
        origin, target = len(set(before)) == 1, len(set(after)) == 1
        if origin and target:
            agreement = "same_choice" if before == after else "new_choice"
        elif origin:
            agreement = "split"
        else:
            agreement = "converged" if target else "neither"
        rows.append({
            "id": key, "gold": correct, "baseline": before, "candidate": after,
            "baseline_rows": [p[i] for p, _ in left], "candidate_rows": [p[i] for p, _ in right],
            "events": kinds, "changed": diff, "mixed": 0 < diff < len(models),
            "opposite": "loss" in kinds and "gain" in kinds,
            "baseline_unanimous": origin, "candidate_unanimous": target, "agreement": agreement,
        })
    return {
        "rows": rows, "ok": True, "questions": len(rows), "models": len(models),
        "stable": sum(row["changed"] == 0 for row in rows),
        "all_changed": sum(row["changed"] == len(models) for row in rows),
        **{key: sum(row[key] for row in rows)
           for key in ("mixed", "opposite", "baseline_unanimous", "candidate_unanimous")},
    }


def _table(value: Decisions):
    return {"ids": keyed._source(value.ids), "values": keyed._source(value.values)}


def check_panel(gold: Decisions, models: Mapping[str, Track], *, save: Path | None = None) -> dict:
    """Return every aligned vote in answer key order and model insertion order.

    IDs and values must be non-null integers. Each input needs the exact same
    unique IDs. Input positions index the flattened logical Arrow arrays.
    The optional snapshot includes all bytes of each underlying buffer.
    """
    if not models or not all(isinstance(key, str) and key for key in models):
        raise ValueError("supply at least one named model")
    reference = _reference(gold, models)
    case = {"gold": _table(gold), "models": [
        {"baseline": _table(m.baseline), "candidate": _table(m.candidate)} for m in models.values()
    ]}
    proc = subprocess.run([EXE, "--rows"], input=json.dumps(case), capture_output=True, text=True, check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"arrow-panel failed ({proc.returncode}): {(proc.stderr or proc.stdout)[:400]}")
    report = json.loads(proc.stdout)
    if report != reference:
        raise ValueError("the Arrow gather and Lean disagree on a model decision, position or transition")
    audit.save_snapshot(case, save)
    return {"model_order": list(models), "lean": report, "pyarrow": pa.__version__}

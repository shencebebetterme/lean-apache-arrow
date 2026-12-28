#!/usr/bin/env python3
"""Exhaustive decision transitions across two independently permuted models."""

import itertools
import json
import random
import subprocess
import unittest

from test_cli import ROOT
from test_keyed import table, vector


def run(data, *, rows=True, status=0):
    cmd = [ROOT / ".lake/build/bin/arrow-panel"]
    if rows:
        cmd.append("--rows")
    proc = subprocess.run(cmd, check=False, input=json.dumps(data), capture_output=True, text=True, timeout=30)
    if proc.returncode != status:
        raise AssertionError((proc.returncode, proc.stderr[:300], proc.stdout[:300]))
    return json.loads(proc.stdout)


def example():
    return {"gold": table([12, 8, 3], [1, 2, 0]), "models": [
        {"baseline": table([8, 12, 3], [0, 1, 0]), "candidate": table([3, 12, 8], [0, 2, 1])},
        {"baseline": table([12, 3, 8], [2, 0, 1]), "candidate": table([12, 8, 3], [1, 1, 0])},
    ]}


class PanelTests(unittest.TestCase):
    def test_fixture(self):
        data = example()
        self.assertEqual(json.loads((ROOT / "examples/panel.json").read_text()), data)
        summary = run(data, rows=False)
        self.assertEqual(summary, {
            "ok": True, "questions": 3, "models": 2, "all_changed": 1, "mixed": 1,
            "stable": 1, "opposite": 1, "baseline_unanimous": 1, "candidate_unanimous": 2,
        })
        detail = run(data)["rows"]
        self.assertEqual([d["events"] for d in detail], [
            ["loss", "gain"], ["replacement", "missed"], ["retained", "retained"],
        ])
        self.assertEqual(detail[0]["baseline_rows"], [1, 0])
        self.assertEqual(detail[0]["candidate_rows"], [1, 0])

    def test_every_pair_of_three_way_transitions(self):
        cases = list(itertools.product(range(3), repeat=5))
        keys = list(range(-100, -100 + len(cases)))
        rng = random.Random(2309)
        orders = [rng.sample(range(len(cases)), len(cases)) for _ in range(4)]

        def source(j):
            order = orders[j]
            ids = [keys[i] for i in order]
            values = [cases[i][j + 1] for i in order]
            return {"ids": {"chunks": [vector(ids[:41], 8, skip=3), vector(ids[41:], 8)]},
                    "values": {"chunks": [vector(values[:107], skip=6), vector([], skip=7), vector(values[107:])]}}

        data = {"gold": {"ids": {"column": vector(keys, 4)},
                         "values": {"column": vector([x[0] for x in cases])}},
                "models": [{"baseline": source(j), "candidate": source(j + 1)} for j in (0, 2)]}
        rows = run(data)["rows"]
        for i, (r, (gold, a, b, c, d)) in enumerate(zip(rows, cases, strict=True)):
            kinds = {(True, True): "retained", (False, True): "gain", (True, False): "loss"}
            expected = [kinds.get((x == gold, y == gold), "replacement" if x != y else "missed")
                        for x, y in [(a, b), (c, d)]]
            name = {(False, False): "neither", (True, False): "split", (False, True): "converged",
                    (True, True): "same_choice" if a == b else "new_choice"}
            self.assertEqual(r, {
                "agreement": name[a == c, b == d],
                "id": keys[i], "gold": gold, "baseline": [a, c], "candidate": [b, d],
                "baseline_rows": [orders[j].index(i) for j in (0, 2)],
                "candidate_rows": [orders[j].index(i) for j in (1, 3)],
                "events": expected, "changed": (a != b) + (c != d),
                "mixed": (a != b) != (c != d), "opposite": set(expected) == {"gain", "loss"},
                "baseline_unanimous": a == c, "candidate_unanimous": b == d,
            })

    def test_reject_incomplete_panel(self):
        empty = table([], [])
        self.assertEqual(run({"gold": empty, "models": [{"baseline": empty, "candidate": empty}]})["rows"], [])
        for invalid in (
            table([3, 8, 8], [0, 1, 2]), table([3, 8], [0, 1]), table([3, 8, 13], [0, 1, 2]),
            table([3, 8, None], [0, 1, 2]), table([3, 8, 12], [0, 1, None]), table([3, 8, 12], [0]),
        ):
            for side in ("gold", "baseline", "candidate"):
                data = example()
                if side == "gold":
                    data[side] = invalid
                else:
                    data["models"][1][side] = invalid
                self.assertEqual(set(run(data, status=2)), {"ok", "error"})
        for data in ({**example(), "models": []}, {**example(), "invalid": 1}):
            self.assertEqual(set(run(data, status=2)), {"ok", "error"})


if __name__ == "__main__":
    unittest.main()

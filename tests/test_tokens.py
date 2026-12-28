#!/usr/bin/env python3
"""Independent native snapshot tests for earliest generated-token divergence."""

import itertools
import json
import subprocess
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

from test_certificates import elaborate
from test_cli import ROOT, batch, fixture, invoke
from test_keyed import run, vector


def sequences(rows, *, skip=0, hidden=(), offset_width=4):
    # A null list deliberately spans two child cells. Its representation
    # must never be conflated with an empty (or zero-valued) generation.
    child = list(hidden)
    offsets = [0, len(hidden)] if hidden else [0]
    valid = 0
    for row in rows:
        if row is not None:
            valid |= 1 << (len(offsets) - 1)
        child.extend(row if row is not None else [0, 1])
        offsets.append(len(child))
    return {
        "type": "list" if offset_width == 4 else "large_list",
        "offset": int(bool(hidden)), "length": len(rows),
        "validity": valid.to_bytes((len(offsets) + 6) // 8, "little").hex(),
        "offsets": b"".join(i.to_bytes(offset_width, "little") for i in offsets).hex(),
        "child": vector(child, 4, skip=skip),
    }


def requests(ids, rows):
    return {"ids": {"column": vector(ids, 8)}, "values": {"column": sequences(rows)}}


def example():
    return {
        "expected": {
            "ids": {"chunks": [vector([42, -7], 8), vector([81, 2, 0], 8)]},
            "values": {"column": sequences(
                [[10, 11, 12, 13, 14, 15, 99], [0, 99], [], [99], [7, 8]], skip=2, hidden=[-1],
            )},
        },
        "candidate": {
            "ids": {"column": vector([-7, 0, 2, 42, 81], 8)},
            "values": {"chunks": [
                sequences([[0], [7, 8], [99]]),
                sequences([[10, 11, 12, 13, 14, 16, 15, 99], [0]], skip=3, hidden=[None, -1]),
            ]},
        },
    }


class TokenTests(unittest.TestCase):
    def test_sliced_parent_child_and_prefix_cases(self):
        raw = json.loads(fixture("tokens").read_text())
        self.assertEqual(raw, example())
        report = run(raw, "--tokens", "--trace", "--take-indices", status=1)
        self.assertEqual(report["take_indices"], [3, 0, 4, 2, 1])
        self.assertEqual(report["diff"]["rows"], [0, 1, 2])
        self.assertNotIn("value", report["error"]["expected"])
        self.assertNotIn("value", report["error"]["actual"])
        fields = report["tokens"]
        self.assertEqual((fields["expected_count"], fields["actual_count"]), (12, 13))
        self.assertEqual(fields["addresses"], {
            "expected": {"bytes": [32, 36], "child_offset": 2, "children": [1, 8], "chunk": 0,
                         "index": 8, "parent_index": 1},
            "actual": {"bytes": [40, 44], "child_offset": 3, "children": [2, 10], "chunk": 1,
                       "index": 10, "parent_index": 1},
        })
        first = {"row": 0, "id": 42, "candidate_row": 3, "kind": "substitution", "index": 5,
                 "expected_length": 7, "actual_length": 8, "expected": 15, "actual": 16}
        self.assertEqual(fields["first"], first)
        self.assertEqual(fields["changes"], [
            first,
            {"row": 1, "id": -7, "candidate_row": 0, "kind": "early_stop", "index": 1,
             "expected_length": 2, "actual_length": 1, "expected": 99, "actual": None},
            {"row": 2, "id": 81, "candidate_row": 4, "kind": "extra_suffix", "index": 0,
             "expected_length": 0, "actual_length": 1, "expected": None, "actual": 0},
        ])
        for flags in ([], ["--trace", "--summary"]):
            for limit in (0, 1, 2, 3, 4):
                r = run(raw, "--tokens", *flags, "--diff-limit", str(limit), status=1)
                self.assertEqual(r["diff"]["mismatch_count"], 3)
                f = r["tokens"]
                self.assertEqual(f["first"]["index"], 5)
                self.assertEqual(len(f["changes"]), min(limit, 3))
                self.assertEqual([f[k + "_count"] for k in ("substitution", "early_stop", "extra_suffix")], [1]*3)
                for d in [f["first"], *f["changes"]]:
                    self.assertFalse({"id", "expected", "actual"}.intersection(d))
                self.assertEqual("addresses" in f, bool(flags))

    def test_exhaustive_small_pairs_with_empty_and_max_token(self):
        cases = [list(xs) for n in range(4) for xs in itertools.product((0, 2**31-1), repeat=n)]
        pairs = list(itertools.product(cases, repeat=2))
        recs = [{"expected": requests([42], [a]), "candidate": requests([42], [b])} for a, b in pairs]
        reports = batch(recs, "--by-id", "--tokens", "--trace", "--diff-limit", "0")
        for (a, b), r in zip(pairs, reports, strict=True):
            self.assertEqual(r["matches"], a == b)
            f = r["tokens"]
            self.assertEqual((f["expected_count"], f["actual_count"]), (len(a), len(b)))
            self.assertEqual(f["changes"], [])
            if a == b:
                self.assertIsNone(f["first"])
                self.assertNotIn("addresses", f)
                continue
            j = next(k for k in range(max(len(a), len(b))) if a[:k+1] != b[:k+1])
            kind = "early_stop" if j == len(b) else ("extra_suffix" if j == len(a) else "substitution")
            self.assertEqual((f["first"]["index"], f["first"]["kind"]), (j, kind))
            for side, seq in (("expected", a), ("actual", b)):
                self.assertEqual(f["first"][side], seq[j] if j < len(seq) else None)
                if j == len(seq):
                    self.assertIsNone(f["addresses"][side])
                else:
                    self.assertEqual(f["addresses"][side]["bytes"], [4*j, 4*j+4])

    def test_invalid_tokens_and_no_partial_join(self):
        good = requests([0, 1], [[0], []])
        for side in ("expected", "candidate"):
            for bad, code, row, j in (
                (requests([0, 1], [[], None]), "null_sequence", 1, None),
                (requests([0, 1], [[1, None], []]), "null_token", 0, 1),
                (requests([0, 1], [[], [0, 1, -1]]), "negative_token", 1, 2),
                (requests([None, 1], [[], []]), "null_id", 0, None),
                (requests([0, 0], [[], None]), "duplicate_id", 1, None),
            ):
                raw = {"expected": good, "candidate": good, side: bad}
                r = run(raw, "--tokens", "--take-indices", status=2)
                self.assertFalse({"diff", "matches", "tokens", "take_indices"}.intersection(r))
                err = r["error"]
                self.assertEqual((err["code"], err["side"], err["row"], err.get("index")), (code, side, row, j))
                self.assertEqual(invoke("--by-id", "--tokens", "--emit-lean", text=json.dumps(raw), status=2), "")
        for bad, code in ((requests([0], [[]]), "missing_id"), (requests([0, 1, 2], [[], [], []]), "unexpected_id")):
            raw = {"expected": good, "candidate": bad}
            self.assertEqual(run(raw, "--tokens", status=2)["error"]["code"], code)
        # Type checks apply even to typed empty views.
        for child in (vector([], 4, signed=False), vector([], 8), vector([], 2)):
            bad = requests([], [])
            bad["values"]["column"]["child"] = child
            raw = {"expected": bad, "candidate": bad}
            self.assertEqual(run(raw, "--tokens", status=2)["error"]["code"], "token_layout")
        bad = requests([0, 1], [[1], []])
        bad["values"]["column"]["offsets"] = "000000000100000000000000"
        self.assertEqual(run({"expected": good, "candidate": bad}, "--tokens", status=2)["error"]["code"],
                         "descending_offsets")
        for flags in (["--tokens"], ["--by-id", "--tokens", "--tokens"], ["--tokens", "--emit-lean"]):
            self.assertEqual(invoke(*flags, status=2), "")

    def test_complete_replay_and_forged_divergence(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp) / "raw"
            proc = subprocess.run(
                [sys.executable, ROOT / "scripts/certify.py", "--tokens", fixture("tokens"), "--output", folder],
                capture_output=True, cwd=tmp, timeout=180, check=False,
            )
            self.assertEqual(proc.returncode, 1, proc.stderr[:500])
            result = json.loads(proc.stdout)
            self.assertEqual(result, json.loads((folder / "report.json").read_bytes()))
            self.assertEqual(result["diff"]["rows"], [0, 1, 2])
            self.assertEqual(len(result["roots"]), 15)
            self.assertIn("ArrowKeyedCase.tokenWitness", result["roots"])
            self.assertIn("ArrowKeyedCase.tokenTotals", result["roots"])
            self.assertEqual(result["tokens"]["first"]["index"], 5)
            source = (folder / "Proof.lean").read_text()
            control = source.split("theorem tokenResult")[0] + "end ArrowKeyedCase\n"
            declaration = "⟨0, 3, (42), 5, 7, 8, some 15, some 16⟩"
            self.assertEqual(control.count(declaration), 1)
            # Position 6 is a real difference as well, but position 5 is earlier.
            forged = "⟨0, 3, (42), 6, 7, 8, some 99, some 15⟩"
            elaborate(control.replace(declaration, forged), success=False)
            # A missing token is not token zero.
            elaborate(control.replace("some 99, none", "some 99, some 0"), success=False)
            totals = source.split("theorem tokenRows")[0] + "end ArrowKeyedCase\n"
            elaborate(totals.replace("count .earlyStop = 1", "count .earlyStop = 0"), success=False)


if __name__ == "__main__":
    unittest.main()

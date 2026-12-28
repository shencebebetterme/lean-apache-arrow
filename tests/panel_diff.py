#!/usr/bin/env python3
"""Each column has independent Arrow slices and a distinct input permutation."""

import json
import random
import subprocess
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

import pyarrow as pa
from keyed_diff import fragments

from scripts.panel import EXE, Decisions, Track, check_panel


class PanelArrow(unittest.TestCase):
    def test_chunked_and_reordered(self):
        rng = random.Random(706)
        for n in (0, 1, 617):
            ids = rng.sample(range(2**64 - 10000, 2**64), n)
            gold = [rng.randrange(5) for _ in ids]
            master = Decisions(fragments(ids, pa.uint64(), rng), fragments(gold, pa.int32(), rng))

            def table(ty, ids=ids):
                return Decisions(fragments(rng.sample(ids, len(ids)), pa.uint64(), rng),
                                 fragments([rng.randrange(5) for _ in ids], ty, rng))

            models = {key: Track(table(pa.int8()), table(pa.uint16())) for key in ("z", "w", "x", "a")}
            with TemporaryDirectory() as folder:
                saved = Path(folder) / "panel.json"
                result = check_panel(master, models, save=saved)
                self.assertEqual(result["model_order"], list(models))
                native = subprocess.run([EXE, "--rows", saved], capture_output=True, check=True)
                report = result["lean"]
                self.assertEqual(json.loads(native.stdout), report)
            self.assertEqual(report["questions"], n)
            self.assertEqual(n, report["stable"] + report["mixed"] + report["all_changed"])
            for i, entry in enumerate(report["rows"]):
                self.assertEqual((entry["id"], entry["gold"]), (ids[i], gold[i]))
                for j, track in enumerate(models.values()):
                    for field, source in (("baseline", track.baseline), ("candidate", track.candidate)):
                        position = entry[field + "_rows"][j]
                        self.assertEqual(source.ids[position].as_py(), ids[i])
                        self.assertEqual(source.values[position].as_py(), entry[field][j])

    def test_invalid_track(self):
        master = Decisions(pa.array([100, 200]), pa.array([0, 2]))
        for ids, values in (
            ([100, 100], [2, 2]), ([100, 300], [2, 2]), ([100, 200], [None, 1]),
            ([100, 200], [0]), ([100, 200], [0.0, 1.0]), ([100, None], [0, 2]),
        ):
            with self.assertRaises(ValueError):
                check_panel(master, {"a": Track(master, Decisions(pa.array(ids), pa.array(values)))})


if __name__ == "__main__":
    unittest.main()

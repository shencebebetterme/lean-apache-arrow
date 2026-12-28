#!/usr/bin/env python3
"""The measured eight-slot rerun plan must reject an incomplete join."""

import unittest
from pathlib import Path

import duckdb

PLAN = (Path(__file__).resolve().parents[1] / "scripts/distilbert_plan.sql").read_text()


class PlanTests(unittest.TestCase):
    def setUp(self):
        self.db = duckdb.connect(config={"threads": 2})
        self.addCleanup(self.db.close)
        self.db.execute("""
            CREATE TABLE worker_requests AS SELECT i AS sample_id, -1 AS stale
                FROM range(16) t(i) ORDER BY (i * 3) % 16;
            CREATE TABLE original_plan AS SELECT i AS sample_id, i // 8 AS batch_id, i % 8 AS slot
                FROM range(16) t(i);
        """)

    def test_reversed_groups(self):
        rows = self.db.execute(PLAN).fetchall()
        self.assertEqual(rows, [(8 * a + 7 - i, 10000 + a, i) for a in range(2) for i in range(8)])

    def test_reject_invalid_plan(self):
        for change in (
            "DELETE FROM worker_requests WHERE sample_id = 1",
            "INSERT INTO worker_requests VALUES (16, 0)",
            "INSERT INTO worker_requests VALUES (0, 0)",
            "UPDATE worker_requests SET sample_id = NULL WHERE sample_id = 3",
            "UPDATE original_plan SET sample_id = 0 WHERE sample_id = 1",
            "UPDATE original_plan SET slot = 0 WHERE sample_id = 1",
            "UPDATE original_plan SET slot = 8 WHERE sample_id = 1",
            "UPDATE original_plan SET slot = NULL WHERE sample_id = 1",
            "UPDATE original_plan SET batch_id = NULL WHERE batch_id = 0",
            "UPDATE original_plan SET batch_id = 1 WHERE sample_id = 0",
        ):
            with self.subTest(change):
                self.db.execute("BEGIN")
                try:
                    self.db.execute(change)
                    with self.assertRaisesRegex(duckdb.Error, "sample IDs|slots 0 through 7"):
                        self.db.execute(PLAN).fetchall()
                finally:
                    self.db.execute("ROLLBACK")


if __name__ == "__main__":
    unittest.main()

#!/usr/bin/env python3
"""Replay deeply shuffled signed int64 IDs with a deliberately stale int32 label vector."""

import argparse
import json
import random
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

import pyarrow as pa
import pyarrow.parquet as pq

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from scripts.keyed import check_files


def run(root: Path, n: int):
    rng = random.Random(901)
    ids = rng.sample(range(-(1 << 62), (1 << 62) - 1), n)
    labels = [rng.randrange(77) for _ in ids]
    other = rng.sample(ids, n)
    for tag, keys in (("expected", ids), ("actual", other)):
        table = pa.table({"id": keys, "label": pa.array(labels, pa.int32())})
        pq.write_table(table, root / f"{tag}.parquet")
    positions = {key: i for i, key in enumerate(other)}
    changed = [i for i, key in enumerate(ids) if labels[i] != labels[positions[key]]]
    moved = sum(i != positions[key] for i, key in enumerate(ids))
    result = check_files(
        root / "expected.parquet", [root / "actual.parquet"], id_column="id",
        column="label", diff_limit=5, certificate_dir=root / "evidence",
    )
    cert = result["certificate"]
    if (cert["diff"]["rows"] != changed or cert["moved_count"] != moved
            or cert["matches"] != (not changed) or result["lean"]["diff"]["rows"] != changed[:5]):
        raise AssertionError("incomplete comparison proof")
    if n > 128:
        code = (root / "evidence" / "Proof.lean").read_text(encoding="utf-8")
        for marker in ("sourceIds1View", "sourceRows1", "sourceOrder", "candidateOrder"):
            if marker not in code:
                raise AssertionError(f"expected checkpoint {marker}")
    return {
        "rows": n, "moved_count": moved, "changed": len(changed), "roots": len(cert["roots"]),
        "declarations": cert["declarations"], "all_indices_checked": True,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", type=int, default=129)
    parser.add_argument("--output", type=Path, help="new private directory in which to keep both files and proof")
    args = parser.parse_args()
    if args.rows < 1:
        parser.error("supply a positive row count")
    if args.output is None:
        with TemporaryDirectory() as tmp:
            result = run(Path(tmp), args.rows)
    else:
        args.output.mkdir(mode=0o700)
        result = run(args.output, args.rows)
    print(json.dumps(result))


if __name__ == "__main__":
    main()

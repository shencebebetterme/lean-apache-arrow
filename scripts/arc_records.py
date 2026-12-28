"""Recover two decision columns from Lean Quantization's packed ARC evidence."""

from __future__ import annotations

import hashlib
import json
import struct
from pathlib import Path

import pyarrow as pa
import pyarrow.parquet as pq

STRIDE = 44
SPLITS = {"ARC-Challenge": 1172, "ARC-Easy": 2376}
CHALLENGE = SPLITS["ARC-Challenge"]
SIZE = sum(SPLITS.values())
PARTS = {"challenge": (0, CHALLENGE), "easy": (CHALLENGE, SIZE), "all": (0, SIZE)}
CORPUS = {
    "ARC-Challenge": "62f03257e737aed263f55c6abf87c7bb0028a44a6bdd2a26eb1279eb42c1d1e9",
    "ARC-Easy": "4160597d618ae851c7eb04e281574f3f654776216ac6b6641588d64527b47177",
}


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def validate_proofs(model, raw, parts):
    """Check full records and the absolute changed positions in all three source proofs."""
    for section, (start, stop) in PARTS.items():
        entry = parts[section]
        positions = b"".join(struct.pack("<I", i) for i in range(start, stop)
                             if raw[i * STRIDE + 2] != raw[i * STRIDE + 3])
        proof = entry["proof"]
        if (entry["offset"] != start or entry["rows"] != stop - start
                or entry["records_sha256"] != digest(raw[start * STRIDE:stop * STRIDE])
                or entry["changed_sha256"] != digest(positions)
                or proof["root"] != "ArcTrial.result" or proof["declarations"] <= 0
                or proof["exported_bytes_and_positions"] is not True):
            raise ValueError(f"{model}: missing proof record or inconsistent packed records for {section}")


def validate(model, raw, report):
    """Check provenance fields. The source project checks the decision arithmetic."""
    if report["model"] != model or report["protocol"] != "plain-v1":
        raise ValueError(f"{model}: incompatible ARC report")
    for split, expected in CORPUS.items():
        item = report["corpus"][f"arc/{split}/test-00000-of-00001.parquet"]
        if item["sha256"] != expected:
            raise ValueError(f"{model}: different ARC corpus")
    validate_proofs(model, raw, report["recode_vs_raw"])
    widths = bytes(x + 1 for x in raw[::STRIDE])
    for name in ("recode", "raw"):
        run = report["runs"][name]
        if run["extraction"]["widths_sha256"] != digest(widths):
            raise ValueError(f"{model}/{name}: unexpected answer counts")
    return report["runs"]


def reconstruct(source: Path, models, dest: Path, verify: bool):
    """Write explicit projections. The generated Parquet files use new layouts."""
    stats, summaries = {}, {}
    manifest = source / "proofs.json"
    if manifest.exists():
        content = manifest.read_bytes()
        proofs, proof_hash = json.loads(content), digest(content)
    else:
        proofs = None
    for index, model in enumerate(models):
        raw = (source / f"{model}.bin").read_bytes()
        if len(raw) != SIZE * STRIDE:
            raise ValueError(f"{model}: expected {SIZE} records of {STRIDE} bytes")
        stats[model] = {"bytes": len(raw), "records_sha256": digest(raw)}
        if proofs is not None:
            validate_proofs(model, raw, proofs[model])
            stats[model]["proofs_sha256"] = proof_hash
        if verify:
            report = (source / f"{model}.json").read_bytes()
            summaries[model] = validate(model, raw, json.loads(report))
            stats[model]["source_report_sha256"] = digest(report)
        # Header bytes are choice count minus one, gold, recode, raw.
        # The next 40 bytes are two padded score vectors. Do not recompute a winner here.
        fields = {
            "sample_id": pa.array(range(SIZE), pa.int64()),
            "split": pa.array([s for s, count in SPLITS.items() for _ in range(count)]),
            "row": pa.array([i for count in SPLITS.values() for i in range(count)], pa.int32()),
            "choices": pa.array([x + 1 for x in raw[::STRIDE]], pa.int16()),
            "gold": pa.array(list(raw[1::STRIDE]), pa.uint8()),
        }
        for offset, lane in ((2, "recode"), (3, "raw")):
            directory = dest / model / lane
            directory.mkdir(parents=True)
            choices = pa.array(list(raw[offset::STRIDE]), pa.uint8())
            table = pa.table({**fields, "prediction": choices})
            # Vary file row groups between models and paths independently of worker order.
            pq.write_table(table, directory / "decisions.parquet", row_group_size=97 + 7 * index + offset)
    return stats, summaries

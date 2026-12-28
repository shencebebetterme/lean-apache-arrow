"""Pack and verify the nine ARC answer columns used in the ORT rollout."""

from __future__ import annotations

import hashlib
import json
import re
import struct
from pathlib import Path

import pyarrow as pa
import pyarrow.parquet as pq

if __package__:
    from .arc_records import SIZE, SPLITS
else:
    from arc_records import SIZE, SPLITS

MODELS = ("qwen", "q3", "he", "ibm")
COLUMNS = tuple(f"{m}_{s}" for m in MODELS for s in ("off", "default")) + ("qwen_two_off",)
PASSES = ["DivMulFusion", "MatMulScaleFusion"]
FIELDS = ["sample_id", "split", "row", "choices", "gold", "prediction", "length", "last_sha256"]
SCHEMA = pa.schema([("sample_id", pa.uint16()), *[(name, pa.uint8()) for name in ("choices", "gold", *COLUMNS)]])
EVIDENCE = Path(__file__).resolve().parents[1] / "examples" / "ort"
FORMAT = "arc-ort-choices-v1"


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def canonical(record):
    return (json.dumps(record, indent=2, sort_keys=True) + "\n").encode()


def predictions(labels):
    return struct.pack(f"<{len(labels)}i", *labels)


def check_digest(value):
    if not isinstance(value, str) or not re.fullmatch("[0-9a-f]{64}", value):
        raise ValueError("invalid evidence digest")


def split_keys():
    return {
        "sample_id": list(range(SIZE)),
        "split": [name for name, count in SPLITS.items() for _ in range(count)],
        "row": [i for count in SPLITS.values() for i in range(count)],
    }


def validate(table, sources):
    """Check the archive without relying on the order of the source Parquet files."""
    if (not table.schema.equals(SCHEMA) or len(table) != SIZE or any(c.null_count for c in table.columns)
            or table["sample_id"].to_pylist() != list(range(SIZE)) or set(sources) != set(COLUMNS)):
        raise ValueError("expected the complete ordered ARC column archive")
    widths, gold = table["choices"].to_pylist(), table["gold"].to_pylist()
    if any(not 3 <= w <= 5 or g >= w for w, g in zip(widths, gold, strict=True)):
        raise ValueError("invalid option count or answer key")
    signatures = {}
    first = sources[COLUMNS[0]]["summary"]
    for name in COLUMNS:
        model, mode = name.split("_", 1)
        source = sources[name]
        info = source["summary"]
        for key in ("decisions_sha256", "summary_sha256", "last_rows_sha256"):
            check_digest(source[key])
        if source["summary_sha256"] != digest(canonical(info)):
            raise ValueError(f"{name}: summary digest mismatch")
        for key in ("model_proto_sha256", "tokenizer_sha256", "prompts_sha256", "scores_sha256", "final_logits_sha256"):
            check_digest(info[key])
        if (info["protocol"] != "plain-v1" or info["requests"] != SIZE or info["plugin_sha256"] is not None
                or info["optimized"] is not (mode != "off")
                or info.get("disabled", []) != (PASSES if mode == "two_off" else [])
                or info["system"] != first["system"] or info["threads"] != first["threads"]
                or info["lean"]["accepted"] is not True or info["lean"]["rows"] != SIZE
                or info["lean"]["vocab"] != 5 or len(info["answer_ids"]) != 5):
            raise ValueError(f"{name}: incompatible protocol, runtime or optimizer settings")
        signature = tuple(info[key] for key in (
            "model_proto_sha256", "tokenizer_sha256", "prompts_sha256", "answer_ids", "tokens"))
        if signatures.setdefault(model, signature) != signature:
            raise ValueError(f"{name}: model, prompts or tokenization changed between runs")
        labels = table[name].to_pylist()
        if (any(x >= w for x, w in zip(labels, widths, strict=True))
                or info["predicted_sha256"] != digest(predictions(labels))):
            raise ValueError(f"{name}: labels out of range or different from the recorded predictions")
        start = 0
        for split, length in SPLITS.items():
            correct = sum(labels[i] == gold[i] for i in range(start, start+length))
            if info["stats"][split] != {"correct": correct, "rows": length}:
                raise ValueError(f"{name}: recorded split totals disagree")
            start += length


def project(data, name):
    """Recreate a long-form evaluator table with new physical row groups."""
    return pa.table({
        **split_keys(), "choices": data["choices"], "gold": data["gold"], "prediction": data[name],
    })


def load(path):
    record = json.loads((path / "manifest.json").read_bytes())
    archive = (path / "choices.parquet").read_bytes()
    if (record["format"] != FORMAT or record["splits"] != SPLITS or record["choices_sha256"] != digest(archive)):
        raise ValueError("unexpected archive format, splits or content digest")
    table = pq.read_table(pa.BufferReader(archive))
    validate(table, record["sources"])
    return table, record


def capture(roots, output):
    """Read source snapshots once. Retain the original Parquet bytes for a second, independent SQL scan."""
    reference, optimized, two_off = roots
    folders = {f"{m}_{s}": base / m / "stock"
               for m in MODELS for s, base in [("off", reference), ("default", optimized)]}
    folders["qwen_two_off"] = two_off
    data = {"sample_id": list(range(SIZE))}
    keys = split_keys()
    lengths = {}
    sources, original = {}, {}
    for name in COLUMNS:
        folder = folders[name]
        info_bytes = (folder / "summary.json").read_bytes()
        info = json.loads(info_bytes)
        scores = (folder / "choices.f32").read_bytes()
        encoded = (folder / "predicted.i32").read_bytes()
        raw = (folder / "decisions.parquet").read_bytes()
        full = pq.read_table(pa.BufferReader(raw), columns=FIELDS).sort_by("sample_id")
        if (len(full) != SIZE or any(c.null_count for c in full.columns)
                or any(not pa.types.is_integer(full[key].type) for key in FIELDS if key not in ("split", "last_sha256"))
                or any(full[key].to_pylist() != value for key, value in keys.items())):
            raise ValueError(f"{name}: inconsistent ARC IDs or split-local rows")
        for key in ("choices", "gold"):
            items = full[key].to_pylist()
            if data.setdefault(key, items) != items:
                raise ValueError(f"{name}: different question widths or gold labels")
        labels = full["prediction"].to_pylist()
        if (len(scores) != SIZE * 5 * 4 or digest(scores) != info["scores_sha256"]
                or predictions(labels) != encoded or digest(encoded) != info["predicted_sha256"]):
            raise ValueError(f"{name}: scores, predictions or Parquet digest mismatch")
        model = name.split("_", 1)[0]
        counts = full["length"].to_pylist()
        if lengths.setdefault(model, counts) != counts or sum(counts) != info["tokens"]:
            raise ValueError(f"{name}: unexpected prompt lengths")
        last_rows = full["last_sha256"].to_pylist()
        for item in last_rows:
            check_digest(item)
        data[name] = labels
        sources[name] = {
            "summary": info, "summary_sha256": digest(canonical(info)), "source_summary_sha256": digest(info_bytes),
            "decisions_sha256": digest(raw), "last_rows_sha256": digest(b"".join(map(bytes.fromhex, last_rows))),
        }
        original[name] = raw
    table = pa.table(data, schema=SCHEMA)
    validate(table, sources)
    output.mkdir(mode=0o700)
    destination = output / "choices.parquet"
    pq.write_table(table, destination, row_group_size=SIZE, compression="zstd", compression_level=9,
                   use_dictionary=["choices", "gold", *COLUMNS], write_page_checksum=True)
    record = {"format": FORMAT, "splits": SPLITS, "choices_sha256": digest(destination.read_bytes()), "sources": sources}
    (output / "manifest.json").write_bytes(canonical(record))
    restored, metadata = load(output)
    if not table.equals(restored) or metadata != record:
        raise ValueError("the packed data changed during serialization")
    return table, record, original

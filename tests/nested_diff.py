#!/usr/bin/env python3
"""Differential cases using PyArrow filters, parent indices and IPC writers."""

from __future__ import annotations

import json
import random
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

import pyarrow as pa
import pyarrow.compute as pc
import pyarrow.parquet as pq

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from scripts import capture_nested as capture
from scripts import nested
from scripts.replay import invoke
from scripts.replay import replay as independent

SCHEMA = pa.schema([("ts", pa.timestamp("us")), ("items", capture.ITEMS)])


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def replay(doc, error=None):
    _, stats = nested.verify(json.dumps(doc).encode())
    check(stats["error"] == error and stats["accepted"] == (error is None), stats)
    return stats


def capture_cli(directory, *args):
    subprocess.run(
        [sys.executable, ROOT / "scripts/capture_nested.py", directory, *args],
        check=True,
        cwd=directory.parent,
        stdout=subprocess.PIPE,
        timeout=60,
    )


def recorded(directory):
    actual = directory / "fresh"
    capture_cli(actual)
    check(
        sorted(p.name for p in actual.iterdir())
        == ["nested-alt.json", "nested-local.json", "nested-safe.json"],
        "unexpected capture files",
    )
    for file in sorted(actual.iterdir()):
        raw = file.read_bytes()
        check(raw == (ROOT / "examples" / file.name).read_bytes(), file.name)
        # Compile only the issuer's regenerated source in a private module.
        # Replay all five named theorems, including the rejection on the actual IPC failure.
        work = directory / file.stem
        work.mkdir()
        proof, stats = nested.generate(raw)
        check(stats["accepted"] == (file.stem != "nested-local"), file.name)
        (work / "Nested.lean").write_bytes(proof)
        invoke(
            "lean",
            "--trust=0",
            "-DwarningAsError=true",
            "-s64000",
            "-j1",
            "-o",
            "Nested.olean",
            "Nested.lean",
            work=work,
        )
        invoke("leanchecker", "Nested", work=work)
        names = ["layout", "observation", "result"]
        names.extend(["checked", "unique"] if stats["accepted"] else ["firstOwner", "rejected"])
        independent("Nested", ["NestedReplay." + name for name in names], work=work)


def masks():
    raw = capture.fixture()
    groups, source = capture.read_source(raw, demo=True)
    query = {"beforeUs": 48 * capture.HOUR, "atUs": capture.HOUR}
    mask = capture.predicate(groups, *query.values())
    kept = capture.filtered_table(source, mask)
    flat = capture.ipc_roundtrip(capture.flatten(kept))
    # This unfiltered physical view has six hidden children. Independent
    # kernels return streams of different lengths. Do not zip and truncate.
    hidden = source["items"].chunk(2)
    check(
        len(pc.list_parent_indices(hidden)) == 6 and len(pc.list_flatten(hidden)) == 0,
        "expected hidden span behavior",
    )
    try:
        capture.flatten(source)
    except ValueError as exc:
        check("zero-length spans" in str(exc), exc)
    else:
        raise AssertionError("accepted a parent vector of the wrong length")

    def run(error, *, flags=mask, rows=kept, delivery=flat):
        return replay(capture.snapshot(raw, groups, source, query, flags, rows, delivery), error)

    # Reconstructing the struct from just .field(0) drops its parent bitmap.
    v = flat["item"].combine_chunks().field("v")
    exposed = pa.StructArray.from_arrays([v], fields=list(capture.ITEM))
    changed = capture.ipc_roundtrip(flat.set_column(4, "item", exposed))
    check(changed["item"][1].as_py() == {"v": 311}, "hidden field not exposed")
    result = run("child_payload", delivery=changed)
    check((result["ownerErrors"], result["payloadErrors"]) == ([], [1, 5]), result)

    # Replacing a null list with [] leaves both exploded streams unchanged.
    filled = kept.set_column(3, "items", pc.fill_null(kept["items"], pa.scalar([], capture.ITEMS)))
    check(capture.flatten(filled).equals(flat), "expected identical children")
    result = run("filtered_payload", rows=filled)
    check((result["nestedErrors"], result["payloadErrors"]) == ([1], []), result)

    # False and null have identical selection behavior under drop-null.
    flags = pc.fill_null(mask, False)
    check(capture.filtered_table(source, flags).equals(kept), "unexpected filter change")
    result = run("filter_mask", flags=flags)
    check(result["maskErrors"] == [5, 6, 7, 8, 11] and not result["payloadErrors"], result)


def parquet(groups):
    sink = pa.BufferOutputStream()
    with pq.ParquetWriter(sink, SCHEMA, compression="NONE") as writer:
        for group in groups:
            writer.write_table(pa.Table.from_pylist(group, schema=SCHEMA))
    return sink.getvalue().to_pybytes()


def varied(run):
    """Independent ordered source before any Arrow encoding."""
    rng = random.Random(801 + run)
    count, at, before = run + 4, 23 + run * 123457, 3 * nested.DAY
    rows, groups = [], []
    for i in range(count):
        ts = rng.choice([None, at, before + at, at + 1, at + nested.DAY])
        choices = [None, {"v": None}, {"v": -1}, {"v": 0}, {"v": 32767}, {"v": -32768}]
        values = rng.choice([None, [], rng.choices(choices, k=rng.randrange(1, 6))])
        if i in (0, count - 1):
            ts = at
            values = [{"v": 32767}, None, {"v": None}, {"v": -32768}]
        rows.append({"ts": ts, "items": values})
    while rows:
        size = rng.randrange(1, 5)
        groups.append(rows[:size])
        rows = rows[size:]
    return groups, before, at


def oracle(groups, before, at):
    """Use the original Python rows. Never infer ownership from an Arrow payload."""
    selected, owners, payloads = [], [], []
    index = 0
    for g, rows in enumerate(groups):
        for local, row in enumerate(rows):
            stamp = row["ts"]
            if stamp is not None and stamp < before and stamp % nested.DAY == at:
                selected.append([index, g, local])
                for slot, child in enumerate(row["items"] or []):
                    owners.append([index, g, local, slot])
                    payloads.append(None if child is None else (child["v"],))
            index += 1
    return selected, owners, payloads


def compare(groups, before, at, *, wrong=False):
    selected, owners, payloads = oracle(groups, before, at)
    raw = parquet(groups)
    doc = capture.observe(raw, before, at, wrong=wrong)
    check(doc["selected"] == selected, doc["selected"])
    reader = nested.Reader()
    output, _ = reader.chunks(doc["flat"], reader.structs, nested.MAX_CHILDREN)
    check(output == payloads, output)
    differences = [i for i, (x, y) in enumerate(zip(owners, doc["owners"], strict=True)) if x != y]
    check(bool(differences) == wrong, differences)
    result = replay(doc, "child_owner" if wrong else None)
    check(result["ownerErrors"] == differences and not result["payloadErrors"], result)
    return len(owners), len(differences)


def custom_files(directory):
    groups, before, at = varied(7)
    data = parquet(groups)
    decoded, table = capture.read_source(data, demo=False)
    kept = capture.filtered_table(table, capture.predicate(decoded, before, at))
    bad = capture.flatten(kept, wrong=True)
    path = directory / "source.parquet"
    path.write_bytes(data)
    filtered, flat = directory / "filtered.arrow", directory / "flat.arrow"
    for dest, table in [(filtered, kept), (flat, bad)]:
        with pa.ipc.new_file(str(dest), table.schema) as writer:
            writer.write_table(table)
    for name, args, fault in [
        ("correct", [], None),
        ("wrong", ["--filtered", filtered, "--writeback", flat], "child_owner"),
    ]:
        target = directory / name
        capture_cli(target, "--parquet", path, "--before-us", str(before), "--at-us", str(at), *args)
        replay(json.loads((target / "nested.json").read_bytes()), fault)


def main():
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        recorded(directory)
        custom_files(directory)
    masks()
    children, redirects = 0, 0
    for run in range(16):
        values = varied(run)
        n, _ = compare(*values)
        children += n
        if run % 2 == 0:
            _, changed = compare(*values, wrong=True)
            redirects += changed
    # Empty file, selected empty/null lists, absent results, one null field,
    # maximum child count in a single parent, and all four levels of tags.
    edge = [
        [],
        [{"ts": 0, "items": []}, {"ts": 0, "items": None}],
        [{"ts": None, "items": [{"v": 3}]}, {"ts": 1, "items": [{"v": 4}]}],
        [{"ts": 0, "items": [{"v": None}]}],
        [{"ts": 0, "items": [{"v": -k} for k in range(256)]}],
        [{"ts": 0, "items": [{"v": k}, None, {"v": None}, {"v": -k}]} for k in range(64)],
    ]
    for rows in edge:
        groups = [rows[i : i + 4] for i in range(0, len(rows), 4)] or [[]]
        n, _ = compare(groups, 1, 0)
        children += n
    print(
        f"Nested Arrow: 3 exact recaptures with Nanoda, 35 further kernel replays (23 accepted, 12 refused), "
        f"{children} children in 22 reference files, {redirects} wrong tags in 8 chunk-local gathers"
    )


if __name__ == "__main__":
    main()

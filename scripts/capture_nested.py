#!/usr/bin/env python3
"""Capture nested Arrow filtering, per-chunk List flattening and an IPC writeback."""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import sys
from pathlib import Path

import pyarrow as pa
import pyarrow.compute as pc
import pyarrow.parquet as pq

if __package__:
    from . import nested
else:
    import nested

HOUR = 3_600_000_000
ITEM = pa.struct([("v", pa.int16())])
ITEMS = pa.list_(ITEM)
KEYS = ("id", "group", "row")
FILTERED = pa.schema([(k, pa.uint32()) for k in KEYS] + [("items", ITEMS)])
DELIVERY = pa.schema([(k, pa.uint32()) for k in (*KEYS, "slot")] + [("item", ITEM)])
FIXTURE_SHA = "bec7f7129bbcaaa23b5231c01703dbac14cfb448ed4f3a6099b82da349d84d85"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def fixture():
    """Recreate lean-parquet's seven-group file locally, with the same schema and bytes."""
    hours = [[53, 54], [23, 25, 26], [None] * 4, [25, 25, None], [48, 50, 51], [24, 25, 26, 27, 28], [99]]
    schema = pa.schema([("id", pa.int64()), ("ts", pa.timestamp("us"))])
    sink = pa.BufferOutputStream()
    position = 0
    with pq.ParquetWriter(sink, schema, compression="NONE") as writer:
        for group in hours:
            ts = [None if h is None else h * HOUR for h in group]
            ids = list(range(position, position + len(ts)))
            writer.write_table(pa.table([ids, ts], schema=schema))
            position += len(ts)
    raw = sink.getvalue().to_pybytes()
    require(hashlib.sha256(raw).hexdigest() == FIXTURE_SHA, "fixture Parquet bytes changed")
    return raw


def enrichment(i, stamp):
    """Deterministic extra List column, not part of the two-column source file.

    The outer flag masks the list. Each pair inside carries (struct valid, field).
    Even masked rows can own a nonempty physical span.
    """
    if stamp is None or i == 9:
        return False, [(True, 300 + i)]
    if i == 10:
        return True, []
    h = stamp // HOUR
    if h == 25:
        return True, [(True, h), (False, 311), (True, None), (True, -h)]
    if h == 48:
        return True, [(True, h), (False, -120)]
    if h == 24:
        return True, [(True, h), (True, None), (True, -h)]
    return True, [(True, h)]


def sliced_lists(rows, *, start=7, struct_start=2, field_start=3):
    """Build physical nonzero offsets at all three levels, before filtering."""
    guarded = [(True, [(True, 111)])] * start + rows + [(True, [(True, 112)])]
    offsets = [0]
    children = [(True, 222)] * struct_start
    for _, elems in guarded:
        children.extend(elems)
        offsets.append(offsets[-1] + len(elems))
    field = pa.array([333] * field_start + [v for _, v in children], pa.int16()).slice(field_start)
    structs = pa.StructArray.from_arrays(
        [field], fields=list(ITEM), mask=pa.array([not ok for ok, _ in children], pa.bool_())
    ).slice(struct_start)
    lists = pa.ListArray.from_arrays(
        pa.array(offsets, pa.int32()), structs, mask=pa.array([not ok for ok, _ in guarded], pa.bool_())
    ).slice(start, len(rows))
    lists.validate(full=True)
    return lists


def read_source(raw, *, demo):
    parquet = pq.ParquetFile(pa.BufferReader(raw))
    require(
        0 < parquet.num_row_groups <= nested.MAX_CHUNKS and parquet.metadata.num_rows <= nested.MAX_ROWS,
        "expected 1..24 groups and at most 64 rows",
    )
    columns = ["id", "ts"] if demo else ["ts", "items"]
    groups, ids, group_ids, local, chunks = [], [], [], [], []
    for g in range(parquet.num_row_groups):
        table = parquet.read_row_group(g, columns=columns, use_threads=False)
        table.validate(full=True)
        require(
            table.column_names == columns and table["ts"].type == pa.timestamp("us"),
            "expected ts:timestamp[us] without a timezone",
        )
        stamps = table["ts"].cast(pa.int64()).to_pylist()
        require(all(t is None or t >= 0 for t in stamps), "negative timestamp")
        rows = list(range(len(ids), len(ids) + len(stamps)))
        if demo:
            require(table["id"].to_pylist() == rows, "source row IDs changed")
        else:
            require(table["items"].type == ITEMS, "expected items:list<struct<v:int16>>")
            chunks.extend(table["items"].chunks)
        groups.append(stamps)
        ids.extend(rows)
        group_ids.extend([g] * len(stamps))
        local.extend(range(len(stamps)))
    if demo:
        enriched = [enrichment(i, t) for i, t in enumerate(t for xs in groups for t in xs)]
        # Input chunks, row groups and the Boolean mask have independent boundaries.
        boundaries = [0, 4, 5, 12, 12, 17, 21]
        chunks = [sliced_lists(enriched[a:b]) for a, b in itertools.pairwise(boundaries)]
    table = pa.table([ids, group_ids, local, pa.chunked_array(chunks, type=ITEMS)], schema=FILTERED)
    table.validate(full=True)
    return groups, table


def predicate(groups, before, at):
    ts = pa.array([t for group in groups for t in group], pa.timestamp("us"))
    early = pc.less(ts, pa.scalar(before, ts.type))
    time = pc.cast(ts, pa.time64("us"))
    matches = pc.equal(time, pa.scalar(at, time.type))
    mask = pc.and_kleene(early, matches)
    guarded = pa.concat_arrays([pa.array([False] * 5), mask, pa.array([True])])
    cuts = sorted({0, *(min(len(mask), n) for n in (6, 10, 16)), len(mask)})
    parts = [guarded.slice(5 + a, b - a) for a, b in itertools.pairwise(cuts)]
    return pa.chunked_array(parts, pa.bool_())


def filtered_table(table, mask):
    kept = table.filter(mask, null_selection_behavior="drop").combine_chunks()
    if len(kept) <= 1:
        return kept
    # Hand out slices of one materialization to three workers. The middle
    # slice in the first capture contains one null list and one empty list.
    return pa.concat_tables([kept.slice(0, 1), kept.slice(1, len(kept) - 2), kept.slice(len(kept) - 1)])


def flatten(filtered, *, wrong=False):
    """Measure both a correct owner gather and a common chunk-local indexing error."""
    result = []
    for batch in filtered.to_batches():
        lists = batch.column("items")
        children = pc.list_flatten(lists)
        parent = pc.list_parent_indices(lists)
        require(
            len(parent) == len(children),
            "materialize null lists with zero-length spans before list_parent_indices",
        )
        # Parent indices start at zero on *each* ListArray, including a nonzero slice.
        target = filtered if wrong else batch
        owners = [pc.take(target.column(name), parent) for name in KEYS]
        first = lists.offsets[0].as_py()
        starts = pc.take(lists.offsets, parent)
        slots = pc.subtract(pa.array(range(first, first + len(children)), pa.int32()), starts)
        result.append(pa.table(owners + [slots.cast(pa.uint32()), children], schema=DELIVERY))
    return pa.concat_tables(result) if result else DELIVERY.empty_table()


def ipc_roundtrip(table):
    sink = pa.BufferOutputStream()
    with pa.ipc.new_file(sink, table.schema) as writer:
        writer.write_table(table)
    return pa.ipc.open_file(pa.BufferReader(sink.getvalue())).read_all()


def raw_buffer(buffer):
    return buffer.to_pybytes().hex() if buffer is not None else None


def view(array):
    return {"offset": array.offset, "length": len(array), "valid": raw_buffer(array.buffers()[0])}


def struct_view(array):
    field = array.field("v")
    valid, data = field.buffers()
    return dict(
        **view(array), fieldOffset=field.offset, fieldValid=raw_buffer(valid), data=raw_buffer(data) or ""
    )


def list_view(array):
    return dict(**view(array), offsets=raw_buffer(array.buffers()[1]), child=struct_view(array.values))


def tags(table, columns):
    require(all(table[k].null_count == 0 for k in columns), "null tag")
    return [list(row) for row in zip(*(table[k].to_pylist() for k in columns), strict=True)]


def snapshot(raw, groups, source, query, mask, filtered, delivery):
    for table, schema in [(source, FILTERED), (filtered, FILTERED), (delivery, DELIVERY)]:
        table.validate(full=True)
        require(table.schema.equals(schema), f"expected {schema}")
    mask.validate(full=True)
    require(mask.type == pa.bool_(), "expected a Boolean mask")
    return {
        "format": "arrow-nested-v1",
        "source": {"sha256": hashlib.sha256(raw).hexdigest(), "pyarrow": pa.__version__},
        "groups": groups,
        "query": query,
        "lists": [list_view(c) for c in source["items"].chunks],
        "mask": [dict(**view(c), bits=raw_buffer(c.buffers()[1]) or "") for c in mask.chunks],
        "selected": tags(filtered, KEYS),
        "filtered": [list_view(c) for c in filtered["items"].chunks],
        "owners": tags(delivery, (*KEYS, "slot")),
        "flat": [struct_view(c) for c in delivery["item"].chunks],
    }


def observe(raw, before, at, *, demo=False, wrong=False, filtered=None, writeback=None):
    groups, source = read_source(raw, demo=demo)
    mask = predicate(groups, before, at)
    kept = filtered_table(source, mask) if filtered is None else filtered
    require(kept.schema.equals(FILTERED), f"expected {FILTERED}")
    kept.validate(full=True)
    delivery = ipc_roundtrip(flatten(kept, wrong=wrong)) if writeback is None else writeback
    return snapshot(raw, groups, source, {"beforeUs": before, "atUs": at}, mask, kept, delivery)


def captures():
    data = fixture()
    return {
        "nested-safe": observe(data, 48 * HOUR, HOUR, demo=True),
        "nested-alt": observe(data, 52 * HOUR, 0, demo=True),
        "nested-local": observe(data, 48 * HOUR, HOUR, demo=True, wrong=True),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="new or empty private directory")
    parser.add_argument("--parquet", type=Path, help="source with ts and items columns")
    parser.add_argument("--before-us", type=int)
    parser.add_argument("--at-us", type=int)
    parser.add_argument("--filtered", type=Path, help="observed filtered IPC file")
    parser.add_argument("--writeback", type=Path, help="observed flattened IPC file")
    args = parser.parse_args()
    require(pa.__version__ == "27.0.0" and sys.byteorder == "little", "use PyArrow 27.0.0 on little endian")
    args.directory.mkdir(mode=0o700, parents=True, exist_ok=True)
    require(not any(args.directory.iterdir()), "output directory must be empty")
    if args.parquet:
        require(args.before_us is not None and args.at_us is not None, "supply both query parameters")
        nested.nat(args.before_us, 2**63 - 1)
        nested.nat(args.at_us, nested.DAY - 1)
        kept = pa.ipc.open_file(args.filtered).read_all() if args.filtered else None
        delivery = pa.ipc.open_file(args.writeback).read_all() if args.writeback else None
        records = {
            "nested": observe(
                args.parquet.read_bytes(), args.before_us, args.at_us, filtered=kept, writeback=delivery
            )
        }
    else:
        require(
            all(v is None for v in (args.before_us, args.at_us, args.filtered, args.writeback)),
            "custom options require --parquet",
        )
        records = captures()
    # Enforce the offline wire bounds before saving. A well-formed refusal
    # must remain capturable, even when the observed writer is wrong.
    files = {k: (json.dumps(r, indent=2) + "\n").encode() for k, r in records.items()}
    for raw in files.values():
        nested.generate(raw)
    for name, raw in files.items():
        with (args.directory / (name + ".json")).open("xb") as f:
            f.write(raw)
    print(json.dumps({k: {"selected": v["selected"], "owners": v["owners"]} for k, v in records.items()}))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, OverflowError, LookupError, pa.ArrowException) as exc:
        raise SystemExit(f"capture_nested: {exc}") from None

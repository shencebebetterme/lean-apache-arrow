#!/usr/bin/env python3
"""Join ARC decisions from concurrent workers and audit each question with Lean."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import struct
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from tempfile import TemporaryDirectory

import duckdb
import pyarrow as pa
import pyarrow.compute as pc
import pyarrow.parquet as pq

if __package__:
    from .arc_records import SPLITS, reconstruct
    from .certify_panel import (
        by_events,
        certify,
        check_patterns,
        wrong_ids,
        wrong_summary,
    )
    from .panel import Decisions, Track, check_panel
else:
    from arc_records import SPLITS, reconstruct
    from certify_panel import (
        by_events,
        certify,
        check_patterns,
        wrong_ids,
        wrong_summary,
    )
    from panel import Decisions, Track, check_panel

FIELDS = ["sample_id", "split", "row", "choices", "gold", "prediction"]
SQL = Path(__file__).with_suffix(".sql")
AGREEMENT = ("same_choice", "new_choice", "split", "converged", "neither")


@dataclass(frozen=True)
class Delivery:
    answers: Decisions
    file_rows: list[int]
    stats: dict


def buffers(array):
    return tuple((b.address, b.size) if b is not None else None for b in array.buffers())


def receive(path: Path, phase: int, workers: int, chunk: int) -> Delivery:
    """Read each Parquet row group once, then deliver slices in worker order."""
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    buckets = [[] for _ in range(workers)]
    tracked = ("sample_id", "prediction")
    position = 0
    with pq.ParquetFile(path) as reader:
        schema = reader.schema_arrow
        for name in FIELDS:
            if schema.names.count(name) != 1:
                raise ValueError(f"{path}: expected a single {name} field")
            ty = schema.field(name).type
            if not (pa.types.is_string(ty) if name == "split" else pa.types.is_integer(ty)):
                raise ValueError(f"{path}: invalid type for {name}")
        groups = reader.num_row_groups
        seq = 0
        for group in range(groups):
            table = reader.read_row_group(group, columns=FIELDS, use_threads=False)
            if any(col.null_count for col in table.columns):
                raise ValueError(f"{path}: null metadata or choice")
            owners = {key: {buffers(c) for c in table[key].chunks} for key in tracked}
            for batch in table.to_batches(max_chunksize=chunk):
                if any(buffers(batch[key]) not in owners[key] for key in tracked):
                    raise ValueError("a worker slice changed Arrow buffers")
                buckets[(seq + phase) % workers].append((batch, position))
                seq += 1
                position += len(batch)
    if not position:
        raise ValueError(f"{path}: empty input")
    batches, order = [], []
    for bucket in buckets:
        for batch, start in bucket:
            batches.append(batch)
            order.extend(range(start, start + len(batch)))
    rows = pa.Table.from_batches(batches)
    for key in tracked:
        for placed, batch in zip(rows[key].chunks, batches, strict=True):
            view = batch[key]
            if (buffers(placed) != buffers(view) or placed.offset != view.offset or len(placed) != len(view)):
                raise ValueError("concatenating worker views changed the buffer or slice window")
    stats = {
        "rows": len(rows), "sha256": digest, "row_groups": groups, "batches": len(batches),
        "id_prediction_views_checked": len(batches) * len(tracked),
        "offset_batches": sum(bool(batch.column(0).offset) for batch in batches),
        "moved_from_file": sum(i != j for i, j in enumerate(order)),
    }
    return Delivery(Decisions(rows["sample_id"], rows["prediction"]), order, stats)


def read_sql(db, inputs, subset):
    pieces, params = [], []
    for model, lane, path in inputs:
        pieces.append("""
            SELECT ?::INTEGER AS model, ?::INTEGER AS lane, file_row_number AS position,
                   sample_id, split, "row" AS split_row, choices, gold, prediction
            FROM read_parquet(?, file_row_number = true)
        """)
        params.extend([model, lane, str(path)])
    db.execute("CREATE TEMP TABLE scores AS " + " UNION ALL ".join(pieces), params)

    def reject(query, reason):
        if db.execute(query + " LIMIT 1").fetchone():
            raise ValueError(reason)

    reject("""
        SELECT 1 FROM scores WHERE choices NOT BETWEEN 3 AND 5 OR sample_id < 0
            OR prediction NOT BETWEEN 0 AND choices - 1 OR gold NOT BETWEEN 0 AND choices - 1
            OR split_row < 0 OR split_row >= CASE split
                 WHEN 'ARC-Challenge' THEN 1172 WHEN 'ARC-Easy' THEN 2376 ELSE 0 END
    """, "invalid ARC split, row, answer or choice count")
    reject("SELECT 1 FROM scores GROUP BY model, lane, sample_id HAVING count(*) <> 1",
           "duplicate sample ID within a model export")
    reject("SELECT 1 FROM scores GROUP BY split, split_row HAVING count(DISTINCT sample_id) <> 1",
           "one split and row maps to multiple sample IDs")
    reject(f"""
        SELECT 1 FROM scores GROUP BY sample_id
        HAVING count(*) <> {len(inputs)} OR count(DISTINCT (split, split_row, choices, gold)) <> 1
    """, "unequal sample sets or inconsistent question metadata")
    db.execute("CREATE TEMP VIEW master AS SELECT * FROM scores WHERE model=0 AND lane=0")
    gold = db.sql("SELECT sample_id, gold FROM master ORDER BY split, split_row").to_arrow_table()
    if not subset and len(gold) != sum(SPLITS.values()):
        raise ValueError("expected both full test splits, use --subset for an explicit subset")
    # Count the result a tempting join on row alone would produce.
    unsafe_count = db.execute("SELECT count(*) FROM master a JOIN master b USING (split_row)").fetchall()[0][0]
    rows = db.sql(SQL.read_text(encoding="utf-8")).to_arrow_table().to_pylist()
    return Decisions(gold["sample_id"], gold["gold"]), unsafe_count, rows


def compare(gold, deliveries, model_names, lane, variant, oracle, out):
    sources = [deliveries[i, 0] for i in range(len(model_names))]
    targets = [deliveries[i, lane] for i in range(len(model_names))]
    models = {name: Track(a.answers, b.answers) for name, a, b in zip(model_names, sources, targets, strict=True)}
    report = check_panel(gold, models, save=out / "snapshots" / f"{variant}.json")["lean"]
    rows = report.pop("rows")
    result = []
    for actual, row in zip(rows, oracle, strict=True):
        # Trace the worker position back to the original physical file row.
        for key, files in (("baseline", sources), ("candidate", targets)):
            indices = actual[key + "_rows"]
            physical = [f.file_rows[p] for f, p in zip(files, indices, strict=True)]
            if physical != row[key + "_file_rows"]:
                raise ValueError("the worker permutation did not recover the exact Parquet rows")
        if actual["id"] != row["sample_id"] or any(actual[k] != row[k] for k in (
                "gold", "baseline", "candidate", "events", "changed", "mixed", "opposite",
                "baseline_unanimous", "candidate_unanimous", "agreement")):
            raise ValueError("Lean and the independent DuckDB join disagree on a question")
        result.append({
            "variant": variant, "models": model_names, "row": row["split_row"],
            "baseline_worker_rows": actual["baseline_rows"], "candidate_worker_rows": actual["candidate_rows"],
            **{k: v for k, v in row.items() if k not in ("lane", "split_row")},
        })
    counts = Counter(r["agreement"] for r in result)
    report["agreement"] = {key: counts[key] for key in AGREEMENT}
    hist = Counter(r["changed"] for r in result)
    report["changed_models"] = [hist[n] for n in range(len(models) + 1)]
    report["distinct_patterns"] = len({tuple(r["events"]) for r in result})
    report["examples"] = {}
    for key in ("opposite", "mixed", "new_choice", "split", "converged"):
        for r in result:
            match = r[key] if key in ("opposite", "mixed") else r["agreement"] == key
            if match:
                report["examples"][key] = {k: r[k] for k in (
                    "sample_id", "split", "row", "gold", "baseline", "candidate", "events",
                )}
                break
    return report, result


def bind_runs(result, inputs, lanes, questions, verify, summaries):
    """Recover each upstream little-endian decision vector in canonical order."""
    n = result["questions"]
    if verify and any(r["sample_id"] != i % n for i, r in enumerate(questions)):
        raise ValueError("the ARC evaluator numbers samples in split and row order")
    prompts = {}
    for i, k, path in inputs:
        name = f"{result['models'][i]}/{lanes[k]}"
        stats = result["files"][name]
        field = "candidate" if k else "baseline"
        start = max(k - 1, 0) * n
        segment = questions[start:start+n]
        raw = b"".join(struct.pack("<i", r[field][i]) for r in segment)
        stats["predicted_sha256"] = hashlib.sha256(raw).hexdigest()
        if not verify:
            continue
        if summaries:
            info = summaries[result["models"][i]][lanes[k]]
        else:
            record = (path.parent / "summary.json").read_bytes()
            stats["summary_sha256"] = hashlib.sha256(record).hexdigest()
            info = json.loads(record)
        if (info["protocol"] != "plain-v1" or info["requests"] != n
                or info["predicted_sha256"] != stats["predicted_sha256"]):
            raise ValueError(f"{name}: the joined choices do not match the evaluator run")
        expected = {}
        for row in segment:
            part = expected.setdefault(row["split"], {"rows": 0, "correct": 0})
            part["rows"] += 1
            part["correct"] += row[field][i] == row["gold"]
        if info["stats"] != expected:
            raise ValueError(f"{name}: answer key and split totals disagree with the evaluator")
        # Different models can have different tokenizers and prompt lengths.
        signature = (info["tokenizer_sha256"], info["prompts_sha256"], info["answer_ids"], info["optimized"])
        if prompts.setdefault(i, signature) != signature:
            raise ValueError(f"{name}: variants disagree on the prompt or answer encoding")


def against(path: Path, observed: pa.Table, models: list[str], variants: list[str], destination: Path,
            *, history: Path | None = None):
    """Match a prior capture by variant, question and model, allowing a different file layout."""
    fields = ["variant", "models", "sample_id", "split", "row", "choices", "gold", "baseline", "candidate"]
    raw = path.read_bytes()
    previous = pq.read_table(pa.BufferReader(raw), columns=fields, filters=[("variant", "in", variants)])
    if not len(previous) or any(observed[name].type != previous[name].type for name in fields):
        raise ValueError("expected matching question and decision fields in --against")
    original = previous["models"][0].as_py()
    if not original or len(original) != len(models) or set(original) != set(models):
        raise ValueError("different or duplicate model names in --against")
    order = [original.index(model) for model in models]
    result = {"sha256": hashlib.sha256(raw).hexdigest(), "models": original, "take": order, "variants": {}}
    differences, comparison = [], []
    for lane in variants:
        prior = previous.filter(pc.equal(previous["variant"], lane))
        current = observed.filter(pc.equal(observed["variant"], lane))
        if len(current) != len(prior):
            raise ValueError(f"{lane}: different question counts in --against")
        identity = ["sample_id", "split", "row", "choices", "gold"]
        questions = {r["sample_id"]: r for r in current.select(identity).to_pylist()}
        for r in prior.to_pylist():
            if r["models"] != original or questions.get(r["sample_id"]) != {k: r[k] for k in identity}:
                raise ValueError(f"{lane}: inconsistent question or model identity in --against")
            for side in ("baseline", "candidate"):
                values = r[side]
                if (not values or len(values) != len(models)
                        or any(v is None or v < 0 or v >= r["choices"] for v in values)):
                    raise ValueError(f"{lane}: invalid choices in --against")
        # Compare both slots of each named model, independently of the
        # transition tags in the historical report. Reuse the real native
        # ID join and Arrow take checks for these two captures as well.
        slots = [(name, side) for name in models for side in ("baseline", "candidate")]
        tracks = {}
        for j, name in enumerate(models):
            for side in ("baseline", "candidate"):
                before = Decisions(prior["sample_id"], pc.list_element(prior[side], order[j]))
                now = Decisions(current["sample_id"], pc.list_element(current[side], j))
                tracks[f"{name}/{side}"] = Track(before, now)
        gold = Decisions(current["sample_id"], current["gold"])
        compared = check_panel(gold, tracks)["lean"]
        first = None
        count = 0
        for row in compared["rows"]:
            if history is not None:
                comparison.append({
                    "variant": lane, "models": list(tracks), **questions[row["id"]],
                    **{k: v for k, v in row.items() if k not in ("id", "gold", "baseline_rows", "candidate_rows")},
                })
            count += row["changed"]
            if not row["changed"]:
                continue
            for (model, side), old, new in zip(slots, row["baseline"], row["candidate"], strict=True):
                if old != new:
                    key = {"sample_id": row["id"], "model": model, "side": side}
                    first = first or key
                    differences.append({"variant": lane, **key, "prior": old, "current": new})
        result["variants"][lane] = {
            "checked_choices": len(current) * len(slots), "different_choices": count,
            "different_questions": len(current) - compared["stable"], "first": first,
        }
    schema = pa.schema([
        ("variant", pa.string()), ("sample_id", observed["sample_id"].type), ("model", pa.string()),
        ("side", pa.string()), ("prior", pa.int8()), ("current", pa.int8()),
    ])
    if len(differences) != sum(v["different_choices"] for v in result["variants"].values()):
        raise ValueError("inconsistent number of historical choice differences")
    pq.write_table(pa.Table.from_pylist(differences, schema=schema), destination)
    if history is not None:
        pq.write_table(pa.Table.from_pylist(comparison), history, row_group_size=128)
    return result


def run(root, models, baseline, variants, out, *, jobs=4, workers=3, chunk=61, subset=False, proofs=False,
        verify_runs=False, records=False, reference=None, consensus=()):
    lanes = [baseline, *variants]
    if (not models or not variants or len(set(models)) != len(models) or len(set(lanes)) != len(lanes)
            or any(not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]*", name) for name in [*models, *lanes])):
        raise ValueError("expected distinct model names and distinct path names")
    if not set(consensus).issubset(variants):
        raise ValueError("--reject-new-wrong-consensus must name paths in --variants")
    if not (1 <= jobs <= 32 and 1 <= workers <= 256 and 1 <= chunk <= 2**31 - 1):
        raise ValueError("jobs, workers and batch size must be positive and within range")
    metadata, summaries = {}, {}
    if records:
        if subset or lanes != ["recode", "raw"]:
            raise ValueError("--records requires the full recode and raw paths only")
        projected = out / "reconstructed"
        metadata, summaries = reconstruct(root, models, projected, verify_runs)
        root = projected
    inputs = [(i, k, root / name / lane / "decisions.parquet")
              for i, name in enumerate(models) for k, lane in enumerate(lanes)]
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        futures = {(i, k): pool.submit(receive, path, i + k, workers, chunk) for i, k, path in inputs}
        deliveries = {key: task.result() for key, task in futures.items()}
    result = {
        "jobs": jobs, "models": models, "baseline": baseline, "workers": workers, "batch_size": chunk,
        "pyarrow": pa.__version__, "duckdb": duckdb.__version__, "files": {
            f"{models[i]}/{lanes[k]}": delivery.stats for (i, k), delivery in deliveries.items()
        }, "variants": {},
    }
    result["source"] = "records" if records else "parquet"
    if metadata:
        result["record_files"] = metadata
    with duckdb.connect(config={"threads": jobs}) as db:
        gold, extra, joined = read_sql(db, inputs, subset)
        n = len(gold.ids)
        result.update(questions=n, row_only_join_pairs=extra, checked_decision_pairs=n*len(models)*len(variants))
        if len(joined) != n * len(variants):
            raise ValueError("incomplete question matrix")
        (out / "snapshots").mkdir(mode=0o700)
        questions = []
        for k, variant in enumerate(variants, start=1):
            report, rows = compare(gold, deliveries, models, k, variant, joined[(k-1)*n:k*n], out)
            if variant in consensus:
                # Compare the joined outcomes with a separate test on the choices.
                ids = sorted(r["sample_id"] for r in rows
                             if r["agreement"] in ("converged", "new_choice") and r["gold"] not in r["candidate"])
                if ids != wrong_ids(rows):
                    raise ValueError("the agreement classification misses a new unanimous error")
                report["new_wrong_consensus"] = wrong_summary(ids)
            result["variants"][variant] = report
            questions.extend(rows)
        bind_runs(result, inputs, lanes, questions, verify_runs, summaries)
        matrix = pa.Table.from_pylist(questions)
        if reference is not None:
            result["against"] = against(reference, matrix, models, variants, out / "differences.parquet",
                                        history=out / "history.parquet" if proofs else None)
        pq.write_table(matrix, out / "questions.parquet", row_group_size=128)
        db.register("matrix", matrix)
        db.execute("""
            COPY (SELECT variant, models, events, count(*) AS questions, min(sample_id) AS first_id,
                         list(sample_id ORDER BY sample_id) AS sample_ids
                  FROM matrix GROUP BY variant, models, events ORDER BY variant, questions DESC, events)
            TO ? (FORMAT PARQUET)
        """, [str(out / "patterns.parquet")])
    for i, k, path in inputs:
        if hashlib.sha256(path.read_bytes()).hexdigest() != deliveries[i, k].stats["sha256"]:
            raise ValueError(f"export changed during the audit: {path}")
    patterns = out / "patterns.parquet"
    for k, (name, variant) in enumerate(result["variants"].items()):
        if proofs:
            proof = certify(out / "questions.parquet", name, out / f"proof-{name}", patterns=patterns,
                            consensus=name in consensus)
            if (proof["questions"] != n or proof["models"] != models
                    or proof.get("new_wrong_consensus") != variant.get("new_wrong_consensus")
                    or proof["distinct_patterns"] != variant["distinct_patterns"] or
                    any(variant.get(key, variant["agreement"].get(key)) != count
                        for key, count in proof["counts"].items())):
                raise ValueError("certificate and joined summary disagree")
            variant["certificate"] = proof
            if reference is not None:
                historical = result["against"]["variants"][name]
                replayed = certify(out / "history.parquet", name, out / f"history-proof-{name}",
                                   differences=out / "differences.parquet")
                if (replayed["questions"] != n or len(replayed["models"])*n != historical["checked_choices"]
                        or replayed["different_choices"] != historical["different_choices"]
                        or n - replayed["counts"]["stable"] != historical["different_questions"]):
                    raise ValueError("history certificate and individual changes disagree")
                historical["certificate"] = replayed
        else:
            check_patterns(patterns, name, models, by_events(questions[k*n:(k+1)*n]))
    (out / "report.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, help="tree containing MODEL/PATH/decisions.parquet files or packed records")
    parser.add_argument("--models", nargs="+", required=True, help="model folders in output order")
    parser.add_argument("--baseline", default="recode", help="reference path within each model")
    parser.add_argument("--variants", nargs="+", help="paths to compare, default raw and stock, or raw for records")
    parser.add_argument("--records", action="store_true", help="build Parquet projections from MODEL.bin records")
    parser.add_argument("--against", type=Path, help="exit 1 for drift from a previous questions.parquet by model and ID")
    parser.add_argument("--require-stable", nargs="+", default=[], help="exit 1 for any changed choice on these paths")
    parser.add_argument("--reject-new-wrong-consensus", nargs="+", default=[], metavar="VARIANT",
                        help="exit 1 for new unanimous errors on these paths")
    parser.add_argument("--jobs", type=int, default=4, help="parallel file readers (1 to 32)")
    parser.add_argument("--workers", type=int, default=3, help="simulate independent delivery queues (1 to 256)")
    parser.add_argument("--batch-size", type=int, default=61, help="maximum rows per Arrow view")
    parser.add_argument("--subset", action="store_true", help="allow a common subset of the two ARC test splits")
    parser.add_argument("--verify-runs", action="store_true",
                        help="cross-check summary.json files or source MODEL.json reports with --records")
    parser.add_argument("--certify", action="store_true",
                        help="replay each normalized choice and transition, including comparisons with --against")
    parser.add_argument("--output", type=Path, help="new private directory to retain snapshots, tables and proofs")
    args = parser.parse_args()
    if args.variants is None:
        args.variants = ["raw"] if args.records else ["raw", "stock"]
    if not set(args.require_stable).issubset(args.variants):
        parser.error("--require-stable must name paths in --variants")

    def evaluate(out):
        return run(args.root, args.models, args.baseline, args.variants, out,
                   jobs=args.jobs, workers=args.workers, chunk=args.batch_size, subset=args.subset, proofs=args.certify,
                   verify_runs=args.verify_runs, records=args.records, reference=args.against,
                   consensus=args.reject_new_wrong_consensus)

    try:
        if args.output:
            args.output.mkdir(mode=0o700)
            result = evaluate(args.output)
        else:
            with TemporaryDirectory() as tmp:
                result = evaluate(Path(tmp))
    except (OSError, ValueError, RuntimeError, TypeError, LookupError, OverflowError, pa.ArrowException, duckdb.Error) as exc:
        parser.exit(2, f"arc panel: {exc}\n")
    print(json.dumps(result, indent=2))
    unstable = any(result["variants"][name]["stable"] != result["questions"] for name in args.require_stable)
    drift = args.against is not None and any(r["different_choices"] for r in result["against"]["variants"].values())
    consensus_error = any(result["variants"][name]["new_wrong_consensus"]["questions"]
                          for name in args.reject_new_wrong_consensus)
    return int(unstable or drift or consensus_error)


if __name__ == "__main__":
    raise SystemExit(main())

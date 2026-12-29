#!/usr/bin/env python3
"""Run an ONNX classifier, then audit a valid and a stale partitioned writeback.

Data: Aeberhard, S. & Forina, M. (1992), Wine, UCI Machine Learning Repository,
https://doi.org/10.24432/C5PC7J (CC BY 4.0). The scikit-learn copy is split,
standardized and used to train a tiny classifier locally. No model download.
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import duckdb
import numpy as np
import onnx
import onnxruntime as ort
import pyarrow as pa
import pyarrow.compute as pc
import pyarrow.parquet as pq
import sklearn
from onnx import TensorProto, helper, numpy_helper
from sklearn.datasets import load_wine

if __package__:
    from .audit import check_candidate
    from .keyed import _save_take, check_files
    from .verify_keyed import verify
else:
    from audit import check_candidate
    from keyed import _save_take, check_files
    from verify_keyed import verify

DATA_SHA256 = "3a28849ef2366c4b9d4e382b3fa5624a66f693c04d7fdcf43c529bbb0bb338d7"
CREDIT = {
    "dataset": "Aeberhard, S. & Forina, M. (1992). Wine. UCI Machine Learning Repository.",
    "doi": "https://doi.org/10.24432/C5PC7J",
    "license": "https://creativecommons.org/licenses/by/4.0/",
    "processing": "scikit-learn copy, fixed train/test split, standardized features and nearest centroids",
    "sha256": DATA_SHA256,
}


def train():
    features, targets = load_wine(return_X_y=True)
    raw = features.astype("<f8").tobytes() + targets.astype("<i8").tobytes()
    if hashlib.sha256(raw).hexdigest() != DATA_SHA256:
        raise ValueError("unexpected UCI Wine rows or order, install requirements-inference.txt")
    classes = range(3)
    train_ids = np.concatenate([np.flatnonzero(targets == k)[:16] for k in classes])
    ids = np.setdiff1d(np.arange(len(targets), dtype=np.int64), train_ids)
    mean = features[train_ids].mean(axis=0)
    scale = features[train_ids].std(axis=0)
    z = (features - mean) / scale
    centers = np.stack([z[train_ids][targets[train_ids] == k].mean(axis=0) for k in classes])
    distances = ((z[ids, None] - centers[None]) ** 2).sum(axis=-1)
    reference = distances.argmin(axis=1)

    # The squared input norm is the same for each class. Maximizing
    # 2*x·center - |center|² gives the nearest center.
    params = {"mean": mean, "scale": scale, "weight": 2 * centers.T, "bias": -(centers**2).sum(axis=1)}
    nodes = [
        helper.make_node("Sub", ["features", "mean"], ["centered"]),
        helper.make_node("Div", ["centered", "scale"], ["scaled"]),
        helper.make_node("MatMul", ["scaled", "weight"], ["product"]),
        helper.make_node("Add", ["product", "bias"], ["scores"]),
        helper.make_node("ArgMax", ["scores"], ["class"], axis=1, keepdims=0, select_last_index=0),
        helper.make_node("Cast", ["class"], ["label"], to=TensorProto.INT32),
    ]
    graph = helper.make_graph(
        nodes, "wine_centroids",
        [helper.make_tensor_value_info("features", TensorProto.FLOAT, ["batch", 13])],
        [helper.make_tensor_value_info("label", TensorProto.INT32, ["batch"])],
        [numpy_helper.from_array(value.astype(np.float32), name) for name, value in params.items()],
    )
    model = helper.make_model(
        graph, ir_version=10, opset_imports=[helper.make_opsetid("", 19)],
        producer_name="lean-apache-arrow", doc_string=json.dumps(CREDIT, sort_keys=True),
    )
    onnx.checker.check_model(model, full_check=True)
    return model.SerializeToString(), ids, features[ids].astype(np.float32), reference


def run_model(directory: Path):
    model, ids, features, reference = train()
    (directory / "classifier.onnx").write_bytes(model)
    config = ort.SessionOptions()
    config.intra_op_num_threads = 1
    config.inter_op_num_threads = 1
    runtime = ort.InferenceSession(model, sess_options=config, providers=["CPUExecutionProvider"])

    def predict(x):
        return runtime.run(["label"], {"features": x})[0]

    labels = predict(features)
    np.testing.assert_array_equal(labels, reference)
    n = len(ids)
    expected = directory / "expected.parquet"
    pq.write_table(pa.table({
        "source_row": range(n), "sample_id": ids, "label": labels.astype(np.int8),
    }), expected, row_group_size=29)

    # The logical workers run in a fixed completion order. Each predicts
    # mini-batches on its own features. The faulty path flushes labels from
    # the original queue while taking IDs from completed work.
    paths = {"aligned": [], "stale": []}
    offset = 0
    for worker in (2, 0, 1):
        order = np.arange(worker, n, 3)[::-1]
        samples = features[order]
        actual = np.concatenate([predict(samples[i:i+17]) for i in range(0, len(order), 17)])
        np.testing.assert_array_equal(actual, labels[order])
        stale = labels[offset:offset + len(order)]
        for name, values in (("aligned", actual), ("stale", stale)):
            path = directory / f"{name}-{worker}.parquet"
            pq.write_table(pa.table({"sample_id": ids[order], "prediction": values}), path, row_group_size=11)
            paths[name].append(path)
        offset += len(order)
    return expected, paths, hashlib.sha256(model).hexdigest()


def sql_changes(db, source, candidates):
    # Use explicit source row numbers, independent of result order.
    rows = db.execute("""
        SELECT e.source_row
        FROM read_parquet(?) e FULL OUTER JOIN read_parquet(?) p
          ON e.sample_id = p.sample_id
        WHERE e.sample_id IS NULL OR p.sample_id IS NULL
          OR e.label IS DISTINCT FROM p.prediction
        ORDER BY e.source_row
    """, [str(source), [str(p) for p in candidates]]).fetchall()
    return [r[0] for r in rows]


def evaluate(directory: Path, certify: bool):
    source, paths, digest = run_model(directory)
    expected = pq.read_table(source)
    n = len(expected)
    args = {"id_column": "sample_id", "column": "label", "candidate_column": "prediction"}
    results = {}
    with duckdb.connect(config={"threads": 2}) as db:
        for name, files in paths.items():
            candidate = pa.concat_tables([pq.read_table(f) for f in files])
            actual = candidate["prediction"]
            labels = expected["label"].cast(pa.int32())
            histogram = np.bincount(actual.to_numpy()).tolist()
            if histogram != np.bincount(labels.to_numpy()).tolist():
                raise AssertionError("the label histograms must agree")
            positional = check_candidate(labels, [], actual, summary=True, diff_limit=0)
            proof = directory / f"proof-{name}" if certify else None
            report = check_files(source, files, **args, diff_limit=n, summary=True, batch_size=19,
                                 certificate_dir=proof, take_indices=True)
            changed = sql_changes(db, source, files)
            lean = report["lean"]
            order = pa.array(lean["take_indices"], pa.int64())
            restored = pc.take(candidate, order)
            if not restored["sample_id"].equals(expected["sample_id"]):
                raise AssertionError("taking the complete candidate table did not recover source IDs")
            if pc.indices_nonzero(pc.not_equal(labels, restored["prediction"])).to_pylist() != changed:
                raise AssertionError("applying the Lean gather did not reproduce the SQL differences")
            if lean["diff"]["rows"] != changed or lean["diff"]["mismatch_count"] != len(changed):
                raise AssertionError("DuckDB and Lean disagree on changed ID/value pairs")
            counts = (positional["lean"]["diff"]["mismatch_count"], len(changed), lean["moved_count"])
            if counts != {"aligned": (90, 0, 128), "stale": (0, 90, 128)}[name]:
                raise AssertionError(f"unexpected writeback results for {name}: {counts}")
            results[name] = {
                "candidate_files": [f.name for f in files],
                "moved_count": lean["moved_count"],
                "label_histogram": histogram,
                "positional_mismatches": counts[0], "by_id_mismatches": len(changed),
                "first_changed_rows": changed[:5],
            }
            if certify:
                cert = report["certificate"]
                if cert["diff"]["rows"] != changed or cert["matches"] != (name == "aligned"):
                    raise AssertionError("independent proof does not match the SQL join")
                take = proof / "order.arrow"
                _save_take(take, lean["take_indices"])
                _, verified = verify(
                    (proof / "snapshot.json").read_bytes(), (proof / "Proof.lean").read_bytes(),
                    expected=source, candidates=files, batch_size=19, take=take, **args,
                )
                if verified != {k: v for k, v in cert.items() if k != "declarations"}:
                    raise AssertionError("file replay disagrees with Nanoda evidence")
                results[name].update(proof=proof.name, roots=len(cert["roots"]),
                                     declarations=cert["declarations"], take_sha256=cert["take_sha256"],
                                     file_replay=True, files=cert["files"], snapshot_sha256=cert["snapshot_sha256"],
                                     proof_sha256=cert["proof_sha256"])

    valid = paths["aligned"]
    null_case = directory / "null-id.parquet"
    first = pq.read_table(valid[0])
    keys = first["sample_id"].to_pylist()
    keys[0] = None
    pq.write_table(first.set_column(0, "sample_id", pa.array(keys, pa.int64())), null_case)
    rejected = {}
    for code, files in (("duplicate_id", valid + valid[:1]), ("missing_id", valid[:-1]),
                        ("null_id", [null_case, *valid[1:]])):
        response = check_files(source, files, **args)["lean"]
        if response["error"]["code"] != code or "diff" in response:
            raise AssertionError(f"expected an invalid table for {code}")
        rejected[code] = response["error"]["row"]

    summary = {
        "source": CREDIT, "scikit_learn": sklearn.__version__, "onnxruntime": ort.__version__,
        "model_sha256": digest, "pyarrow": pa.__version__, "duckdb": duckdb.__version__,
        "training_rows": 48, "inference_rows": n, **results, "invalid_id_rows": rejected,
    }
    (directory / "report.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="keep the model, partition files and report in a new directory")
    parser.add_argument("--certify", action="store_true", help="independently replay the two valid comparisons")
    args = parser.parse_args()
    if args.output is not None:
        args.output.mkdir(mode=0o700)
        result = evaluate(args.output, args.certify)
    else:
        with TemporaryDirectory() as tmp:
            result = evaluate(Path(tmp), args.certify)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Regression and rejection tests. No Python packages required."""

import itertools
import json
import struct
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake" / "build" / "bin" / "arrow-slice"


def invoke(*args, text="", status=0):
    result = subprocess.run(
        [BIN, *args], input=text, capture_output=True, text=True, check=False, timeout=20
    )
    if result.returncode != status:
        raise AssertionError(
            f"{args}: expected {status}, got {result.returncode}\n"
            f"{result.stdout[:500]}\n{result.stderr[:500]}"
        )
    return result.stdout


def batch(sources, *flags):
    lines = [s if isinstance(s, str) else json.dumps(s) for s in sources]
    result = invoke("--jsonl", *flags, text="\n".join(lines) + "\n")
    decoded = [json.loads(s) for s in result.splitlines()]
    if len(decoded) != len(lines):
        raise AssertionError("unexpected number of responses")
    return decoded


def binary(offsets, *, data="0141", validity=None, width=4, offset=0, length=None):
    fmt = "<i" if width == 4 else "<q"
    return {
        "type": "binary" if width == 4 else "large_binary",
        "offsets": b"".join(struct.pack(fmt, i) for i in offsets).hex(),
        "data": data,
        "validity": validity,
        "length": len(offsets) - 1 - offset if length is None else length,
        "offset": offset,
    }


def fixture(name):
    return ROOT / "examples" / (name + ".json")


class TestCli(unittest.TestCase):
    def test_boundary(self):
        result = json.loads(invoke(fixture("binary"), "--trace"))
        self.assertEqual(result["offset"], 7)
        self.assertEqual(result["values"], ["41", None, ""])
        self.assertEqual(result["null_count"], 1)
        self.assertEqual([r["validity_bit"] for r in result["trace"]], [[0, 7], [1, 0], [1, 1]])
        self.assertEqual([r["bytes"] for r in result["trace"]], [[2, 3], [3, 5], [5, 5]])

    def test_nested(self):
        result = json.loads(invoke("--trace", fixture("nested")))
        self.assertEqual(result["values"], [[7, None], [], None, [-2, 256]])
        self.assertEqual(result["trace"][-1]["children"], [3, 5])
        self.assertEqual(result["trace"][-1]["physical_children"], [4, 6])

    def test_failure_exit_status(self):
        bad = json.loads(invoke(fixture("descending"), status=1))
        self.assertEqual(bad["error"]["code"], "descending_offsets")
        self.assertNotIn("values", bad)
        invoke("--bad", status=2)
        invoke("--jsonl", fixture("binary"), status=2)
        invoke(ROOT / ".lake" / "no-such-file", status=2)
        self.assertIn("Usage", invoke("--help"))

    def test_hidden_bytes_do_not_leak(self):
        src = json.loads(fixture("binary").read_text())
        original = json.loads(invoke("-", text=json.dumps(src)))
        src["column"]["data"] = "787941ffab4243"
        self.assertEqual(json.loads(invoke(text=json.dumps(src))), original)
        summary = json.loads(invoke("--summary", text=json.dumps(src)))
        self.assertEqual(summary, {"ok": True, "offset": 7, "length": 3, "null_count": 1})

    def test_invisible_prefix(self):
        # Exactly the declared view is checked. Earlier offsets are unrelated.
        src = {"column": binary([-1, 1, 2], offset=1, validity="02")}
        self.assertEqual(batch([src])[0]["values"], ["41"])

    def test_rejected_layouts(self):
        malformed = [
            (binary([0, 2, 1], validity="01"), "descending_offsets"),
            (binary([0, 3], validity="00"), "offset_out_of_bounds"),
            (binary([-1, 1]), "negative_offset"),
            (binary([0, -1], width=8), "negative_offset"),
            (binary([0, 2**32], width=8), "offset_out_of_bounds"),
            (binary([0], length=1), "short_offsets"),
            (binary([], length=0), "short_offsets"),
            (binary([3], length=0), "offset_out_of_bounds"),
            (binary([0, 1], validity=""), "short_validity"),
            ({"type": "int64", "length": 1, "data": "00" * 7}, "short_values"),
            ({"type": "bool", "offset": 7, "length": 2, "data": "00"}, "short_bits"),
            (
                {"type": "bool", "offset": 8, "length": 1, "data": "ffff", "validity": "ff"},
                "short_validity",
            ),
            ({"type": "uint8", "offset": 0, "length": 2**63 - 1, "data": ""}, "short_values"),
            (
                {
                    "type": "list",
                    "length": 1,
                    "validity": "00",
                    "offsets": "0000000001000000",
                    "child": binary([0, 3]),
                },
                "offset_out_of_bounds",
            ),
        ]
        results = batch([{"column": col, "slices": [[0, 0]]} for col, _ in malformed])
        for (_, expected), result in zip(malformed, results):
            self.assertFalse(result["ok"])
            self.assertEqual(result["error"]["code"], expected)
        self.assertEqual(results[-1]["error"]["path"], "column.child")

    def test_bad_input_and_recovery(self):
        sample = '{"type":"uint8","length":1,"data":"00"}'
        bad = [
            "",
            "not a snapshot",
            "[]",
            "{}",
            "null",
            '{"column":' + sample + ",}",
            '{"column":' + sample + "}{}",
            '{"column":' + sample + ',"column":null}',
            '{"column":' + sample + ',"colu\\u006dn":null}',
            '{"column":{"type":"int32","length":1e9,"data":""}}',
            '{"column":{"type":"int32","length":01,"data":""}}',
            '{"column":{"type":"int32","length":1.0,"data":""}}',
            {"column": {"type": "binary", "offsets": "00000000", "data": ""}},
            {"column": {"type": "uint8", "length": 1, "data": "00", "offset": None}},
            {"column": {"type": "int8", "length": 1, "data": "F"}},
            {"column": {"type": "int8", "length": 1, "data": "gh"}},
            {"column": {"type": "uint8", "length": 1, "data": "00", "slices": []}},
            {"column": {"type": "float32", "length": 0, "data": ""}},
            {"column": {"type": "bool", "length": -1, "data": ""}},
            {"column": {"type": "bool", "length": 2**63, "data": ""}},
            {"column": binary([0]), "slices": [[-1, 1]]},
            {"column": binary([0]), "slices": [[0]]},
            {"column": binary([0]), "slices": [[1, 2, 3]]},
            {"column": binary([0]), "slices": None},
            {"column": binary([0]), "slice": [0, 0]},
            "[" * 90 + "]" * 90,
        ]
        out = batch(bad + [{"column": binary([0])}])
        for result in out[:-1]:
            self.assertEqual(result["error"]["code"], "input")
        self.assertEqual(out[-1]["values"], [])

    def test_signed_unsigned_extremes(self):
        cases = []
        for bits in (8, 16, 32, 64):
            for signed in (False, True):
                kind = ("int" if signed else "uint") + str(bits)
                bound = 2 ** (bits - int(signed))
                values = [-bound if signed else 0, 1, bound - 1]
                data = b"".join(x.to_bytes(bits // 8, "little", signed=signed) for x in values)
                cases.append(
                    ({"column": {"type": kind, "data": data.hex(), "length": len(values)}}, values)
                )
        results = batch([src for src, _ in cases])
        for (_, values), result in zip(cases, results):
            self.assertEqual(result["values"], values)

    def test_clamped_and_empty(self):
        src = {"column": binary([0, 0, 2], width=8, data="AbFF")}
        results = batch(
            [{**src, "slices": steps} for steps in ([], [[1, 500]], [[2**63 - 1, 2]], [[1, 0], [999, 999]])]
        )
        self.assertEqual([x["values"] for x in results], [["", "abff"], ["abff"], [], []])
        self.assertEqual([x["offset"] for x in results], [0, 1, 2, 1])

    def test_chunks(self):
        out = json.loads(invoke("--trace", fixture("chunks")))
        self.assertEqual(out["offset"], 2)
        self.assertEqual(out["values"], [12, 20, None, 22])
        self.assertEqual(out["chunks"], [[3, 1], [0, 0], [0, 3], [0, 0]])
        self.assertEqual([r["chunk"] for r in out["trace"]], [0, 2, 2, 2])
        self.assertEqual(out["null_count"], 1)
        cases = [{"chunks": []}, {"chunks": [binary([0]), binary([0])], "slices": [[4, 9]]}]
        self.assertEqual([r["values"] for r in batch(cases)], [[], []])

    def test_rejected_chunks(self):
        cases = [
            {"chunks": [binary([0]), binary([0], width=8)]},
            {"chunks": [], "column": binary([0])},
            {"chunks": [{"type": k, "length": 1, "data": "00"} for k in ("int8", "uint8")]},
            {
                "chunks": [
                    {"type": "list", "length": 0, "offsets": "00000000", "child": binary([0], width=width)}
                    for width in (4, 8)
                ]
            },
            {"chunks": [binary([0, 2]), binary([0, 3])], "slices": [[0, 1]]},
        ]
        results = batch(cases)
        for item in results[:-1]:
            self.assertEqual(item["error"]["code"], "input")
        self.assertEqual(results[-1]["error"]["code"], "offset_out_of_bounds")
        self.assertEqual(results[-1]["error"]["path"], "chunks[1]")

    def test_candidate_null_vs_empty(self):
        path = fixture("wrong-mask")
        corrected = fixture("matching-mask")
        expected = json.loads(path.read_text())
        expected["candidate"]["column"]["validity"] = "05"
        self.assertEqual(json.loads(corrected.read_text()), expected)
        self.assertEqual(json.loads(invoke("--trace", corrected)),
                         {"ok": True, "matches": True, "length": 3, "null_count": 1})
        result = json.loads(invoke("--trace", path, status=1))
        error = result["error"]
        self.assertEqual(error["code"], "row_mismatch")
        self.assertEqual(error["row"], 1)
        self.assertEqual(error["expected"]["address"]["index"], 8)
        self.assertIsNone(error["expected"]["value"])
        self.assertEqual(error["actual"]["value"], "")
        summary = json.loads(invoke("--trace", "--summary", path, status=1))["error"]
        self.assertNotIn("value", summary["expected"])
        plain = json.loads(invoke(path, status=1))["error"]
        self.assertNotIn("address", plain["actual"])
        self.assertNotIn("value", plain["actual"])

    def test_candidate_hidden_and_missing(self):
        src = {"column": binary([0, 1, 2], validity="01")}
        good = {**src, "candidate": {"column": binary([0, 1, 1], data="01", validity="01")}}
        shorter = {**src, "candidate": {"column": binary([0, 1])}}
        longer = {**src, "candidate": {"chunks": [src["column"], binary([0, 0], validity="00")]}}
        positive, trunc, extra = batch([good, shorter, longer])
        self.assertEqual(positive, {"ok": True, "matches": True, "length": 2, "null_count": 1})
        self.assertEqual(trunc["error"]["row"], 1)
        self.assertEqual(trunc["error"]["expected"], {"present": True, "null": True})
        self.assertEqual(trunc["error"]["actual"], {"present": False})
        self.assertEqual(extra["error"]["row"], 2)
        self.assertEqual(extra["error"]["expected"], {"present": False})
        self.assertEqual(extra["error"]["actual"], {"present": True, "null": True})

    def test_candidate_rejections(self):
        source = {"column": binary([0, 1])}
        cases = [
            {**source, "candidate": c}
            for c in (
                {"column": binary([0, 1], width=8)},
                {"chunks": [binary([0, 3])]},
                {**source, "slices": []},
                {"candidate": source},
                None,
            )
        ]
        results = batch(cases)
        self.assertEqual(results[0]["error"]["code"], "layout_mismatch")
        self.assertEqual(results[1]["error"]["path"], "candidate.chunks[0]")
        for r in results[2:]:
            self.assertEqual(r["error"]["code"], "input")

    def test_diff_preserves_first(self):
        for name, status, indices, lengths in [
            ("wrong-mask", 1, [1], (3, 3)),
            ("matching-mask", 0, [], (3, 3)),
            ("reordered", 1, [1, 2, 4], (4, 5)),
        ]:
            path = fixture(name)
            for extra in [[], ["--trace"], ["--trace", "--summary"]]:
                old = json.loads(invoke(path, *extra, status=status))
                self.assertNotIn("diff", old)
                for n in (0, 2, 2**63 - 1):
                    report = json.loads(invoke(path, "--diff-limit", str(n), *extra, status=status))
                    diff = report.pop("diff")
                    self.assertEqual(report, old)
                    self.assertEqual(diff, {
                        "expected_length": lengths[0], "actual_length": lengths[1],
                        "mismatch_count": len(indices), "rows": indices[:n],
                    })

    def test_diff_short_bool_sequences(self):
        # Every ordered pair of sequences of length 0..3 over {null, false, true}.
        def packed(rows):
            validity = sum((v is not None) << i for i, v in enumerate(rows))
            values = sum((v is True) << i for i, v in enumerate(rows))
            return {"type": "bool", "length": len(rows),
                    "validity": f"{validity:02x}", "data": f"{values:02x}"}

        alphabet = [None, False, True]
        words = [s for n in range(4) for s in itertools.product(alphabet, repeat=n)]
        pairs = list(itertools.product(words, repeat=2))
        cases = [
            {"column": packed(x), "candidate": {"chunks": [packed(y[:1]), packed(()), packed(y[1:])]}}
            for x, y in pairs
        ]
        missing = object()
        for n in (0, 1, 3):
            results = batch(cases, "--diff-limit", str(n), "--summary")
            for (xs, ys), result in zip(pairs, results):
                both = itertools.zip_longest(xs, ys, fillvalue=missing)
                rows = [i for i, (x, y) in enumerate(both) if x != y]
                self.assertEqual(result["diff"], {
                    "expected_length": len(xs), "actual_length": len(ys),
                    "mismatch_count": len(rows), "rows": rows[:n],
                })
                self.assertEqual(result["ok"], not rows)
                if rows:
                    k = rows[0]
                    error = result["error"]
                    self.assertEqual(error["row"], k)
                    for side, seq in (("expected", xs), ("actual", ys)):
                        meta = {"present": False}
                        if k < len(seq):
                            meta = {"present": True, "null": seq[k] is None}
                        self.assertEqual(error[side], meta)

    def test_diff_bad_options_and_jsonl_recovery(self):
        for args in [(), ("-1",), ("1.0",), (str(2**63),), ("3", "--diff-limit", "2")]:
            invoke("--diff-limit", *args, status=2)
        source = {"column": binary([0, 1])}
        invalid = [{**source, "candidate": c} for c in (
            {"chunks": [binary([0, 1]), binary([0, 3])]},
            {"column": binary([0, 1], width=8)},
        )]
        valid = {"chunks": [], "candidate": {"chunks": []}}
        results = batch([source, *invalid, valid], "--diff-limit", "1")
        self.assertEqual([r["error"]["code"] for r in results[:-1]],
                         ["input", "offset_out_of_bounds", "layout_mismatch"])
        for result in results[:-1]:
            self.assertNotIn("diff", result)
        self.assertTrue(results[-1]["matches"])
        self.assertEqual(results[-1]["diff"]["mismatch_count"], 0)

    def test_diff_large_and_bounded(self):
        size = 2**16
        def bits(byte):
            return {"type": "bool", "length": size, "data": byte * (size // 8)}
        cases = [
            {"column": bits("00"), "candidate": {"column": bits("ff")}},
            {"column": binary([0, size], data="ff" * size), "candidate": {"column": binary([0, 1])}},
        ]
        result, payload = batch(cases, "--diff-limit", "2", "--summary", "--trace")
        self.assertEqual(result["diff"], {"expected_length": size, "actual_length": size,
                                         "mismatch_count": size, "rows": [0, 1]})
        for response in (result, payload):
            self.assertLess(len(json.dumps(response)), 700)
            for field in ("expected", "actual"):
                self.assertNotIn("value", response["error"][field])

    def test_dictionary_nulls_and_addresses(self):
        data = json.loads(fixture("dictionary").read_text())
        out = json.loads(invoke(fixture("dictionary"), "--trace"))
        self.assertEqual((out["null_count"], out["decoded_null_count"]), (1, 2))
        self.assertEqual(out["values"], ["41", None, None, "", "42"])
        self.assertEqual([r["index"] for r in out["trace"]], [7, 8, 9, 10, 11])
        hidden, entry = out["trace"][1:3]
        self.assertFalse(hidden["valid"])
        self.assertIsNone(hidden["dictionary"])
        self.assertTrue(entry["valid"])
        self.assertFalse(entry["decoded_valid"])
        self.assertEqual(entry["dictionary"], {
            "index": 2, "valid": False, "validity_bit": [0, 2], "bytes": [2, 4],
        })
        # Replace the masked key and the two bytes masked by the dictionary.
        column = data["column"]
        column["data"] = "00000000000000007f010203"
        column["dictionary"]["data"] = "784100ff42"
        self.assertEqual(batch([data], "--trace")[0], out)
        # A valid key pointing at null equals a null index after decoding.
        other = {**column, "validity": "800c"}
        match = batch([{**data, "candidate": {"column": other}}], "--diff-limit", "2")[0]
        self.assertTrue(match["matches"])
        self.assertEqual((match["null_count"], match["decoded_null_count"]), (2, 2))
        part = batch([{**data, "slices": [[1, 4], [1, 2]]}], "--summary")[0]
        self.assertEqual(part, {
            "ok": True, "offset": 9, "length": 2, "null_count": 0, "decoded_null_count": 1,
        })

    def test_dictionary_recode(self):
        good = json.loads(invoke("--diff-limit", "2", fixture("dictionary-recode")))
        bad = json.loads(invoke("--trace", "--diff-limit", "2", fixture("dictionary-stale"), status=1))
        self.assertEqual(good["diff"]["mismatch_count"], 0)
        self.assertEqual(bad["diff"]["rows"], [2, 3])
        self.assertEqual(bad["error"]["expected"]["address"]["chunk"], 1)
        self.assertEqual(bad["error"]["expected"]["value"], "42")
        self.assertEqual(bad["error"]["actual"]["value"], "41")
        for side in ("expected", "actual"):
            self.assertEqual(bad["error"][side]["address"]["dictionary"]["index"], 0)

    def test_dictionary_bounds(self):
        table = binary([0, 1, 2])
        cases = []
        for width in [1, 2, 4, 8]:
            ty = f"int{8 * width}"
            source = {"type": "dictionary", "index_type": ty, "dictionary": table, "length": 1}
            for bad in (-1, -(1 << (8 * width - 1)), 2, (1 << (8 * width - 1)) - 1):
                word = bad.to_bytes(width, "little", signed=True).hex()
                col = {**source, "data": word}
                # A zero-length request never bypasses validation.
                cases.append(({"column": col, "slices": [[0, 0]]},
                              "negative_index" if bad < 0 else "index_out_of_bounds"))
                masked = {**col, "validity": "00", "dictionary": binary([0])}
                cases.append(({"column": masked}, None))
                cases.append(({"column": {**col, "offset": 1, "data": word + "00" * width}}, None))
            cases.extend([
                ({"column": {**source, "data": "00" * (width - 1)}}, "short_values"),
                ({"column": {**source, "data": "00" * width, "validity": ""}}, "short_validity"),
                ({"column": {**source, "data": "00" * width, "dictionary": binary([0])}},
                 "index_out_of_bounds"),
            ])
        for result, (src, error) in zip(batch([s for s, _ in cases]), cases):
            if error is None:
                self.assertEqual(result["values"], [None] if "validity" in src["column"] else ["01"])
            else:
                self.assertEqual(result["error"]["code"], error)

    def test_dictionary_layouts(self):
        key = {"type": "dictionary", "index_type": "int8", "length": 1, "data": "00"}
        col = {**key, "dictionary": binary([0, 1])}
        cases = [
            {"column": {**key, "dictionary": binary([0, 1, 3])}},
            {"column": {**col, "index_type": "uint8"}},
            {"column": {**key, "dictionary": col}},
            {"column": {**key, "dictionary": {"type": "bool", "length": 1, "data": "ff"}}},
            {"column": {"type": "list", "length": 0, "offsets": "00000000", "child": col}},
            {"chunks": [col, {**col, "index_type": "int16", "data": "0000"}]},
            {"column": col, "candidate": {"column": binary([0, 1], width=8)}},
        ]
        errors = [r["error"] for r in batch(cases)]
        self.assertEqual(errors[0]["code"], "offset_out_of_bounds")
        self.assertEqual(errors[0]["path"], "column.dictionary")
        self.assertEqual(errors[-1]["code"], "layout_mismatch")
        self.assertTrue(all(error["code"] == "input" for error in errors[1:-1]))

    def test_all_byte_bitmaps(self):
        inputs = [
            {"column": {"type": "bool", "data": "a5", "length": 8, "validity": f"{b:02x}"}}
            for b in range(256)
        ]
        for b, result in enumerate(batch(inputs)):
            expected = [bool(0xA5 & (1 << i)) if b & (1 << i) else None for i in range(8)]
            self.assertEqual(result["null_count"], expected.count(None))
            self.assertEqual(json.dumps(result["values"]), json.dumps(expected))


if __name__ == "__main__":
    unittest.main()

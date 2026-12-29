"""Independent translation of keyed JSON buffers into the Lean certificate grammar."""

import hashlib
import json


def digest(value):
    raw = json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()
    return hashlib.sha256(raw).hexdigest()


def _buffer(value):
    return "⟨#" + str(list(bytes.fromhex(value))) + "⟩"


def _window(desc):
    return f"⟨{desc.get('offset', 0)}, {desc['length']}⟩"


def _column(desc):
    kind = desc["type"]
    valid = desc.get("validity")
    bitmap = "none" if valid is None else "(some " + _buffer(valid) + ")"
    if kind == "bool":
        return f".boolean {bitmap} {_buffer(desc['data'])}"
    if kind in ("list", "large_list", "binary", "large_binary"):
        width = ".i64" if kind.startswith("large") else ".i32"
        offsets = f"⟨{bitmap}, {width}, {_buffer(desc['offsets'])}⟩"
        if kind.endswith("binary"):
            return f".binary {offsets} {_buffer(desc['data'])}"
        child = desc["child"]
        return f".list {offsets} {_window(child)} ({_column(child)})"
    if kind == "dictionary":
        width = desc["index_type"].removeprefix("int")
        keys = f"⟨{bitmap}, .w{width}, {_buffer(desc['data'])}⟩"
        values = desc["dictionary"]
        return f".dictionary {keys} {_window(values)} ({_column(values)})"
    width = kind.removeprefix("u").removeprefix("int")
    signed = "false" if kind.startswith("u") else "true"
    return f".integer {bitmap} .w{width} {signed} {_buffer(desc['data'])}"


def bind(data, proof, report, order, files):
    # Native parsing has already rejected duplicate keys and invalid layouts.
    snapshot = json.loads(data.decode("utf-8"))
    source = proof.decode("utf-8")
    expected = []
    for side, prefix in (("expected", "source"), ("candidate", "candidate")):
        for key, suffix in (("ids", "Ids"), ("values", "Values")):
            name = prefix + suffix
            field = snapshot[side][key]
            chunks = field["chunks"] if "chunks" in field else [field["column"]]
            refs = []
            for i, chunk in enumerate(chunks):
                ref = name + str(i)
                refs.append(ref)
                expected.append(f"def {ref}View : View :=\n  ⟨{_column(chunk)}, {_window(chunk)}⟩\n")
            expected.append(f"def {name} : Chunked := Replay.physical [{', '.join(refs)}]\n")
    expected.append(f"def takeIndices : List Nat := {order}\n")
    if any(item not in source for item in expected):
        raise ValueError("emitted views or take indices disagree with JSON")
    n = report["diff"]["expected_length"]
    if (report["diff"]["actual_length"] != n or sorted(order) != list(range(n))
            or report["moved_count"] != sum(i != j for i, j in enumerate(order))):
        raise ValueError("inconsistent take vector")
    binding = "-- keyed-snapshot-sha256 " + hashlib.sha256(data).hexdigest() + "\n"
    if files is not None:
        binding += "-- keyed-files-sha256 " + digest(files) + "\n"
    # Only lowercase SHA-256 hex is added to the trusted emitter's source.
    return proof + binding.encode("ascii")

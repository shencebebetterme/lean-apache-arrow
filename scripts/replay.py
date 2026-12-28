#!/usr/bin/env python3
"""Replay all public theorem roots in the built library with an independent kernel."""

import json
import os
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MODULE = "Arrow"
CONFIG = {
    "use_stdin": True,
    "pp_to_stdout": True,
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    "unpermitted_axiom_hard_error": True,
    "nat_extension": True,
    "string_extension": True,
    "print_success_message": True,
}


def invoke(*args, stdin=None, stdout=subprocess.PIPE, work=None, lean_threads=None):
    env = None
    if work is None:
        cmd = ["lake", "env", *args]
    else:
        # Never search the input snapshot's directory for compiled Lean modules.
        toolchain = (ROOT / "lean-toolchain").read_text().strip()
        cmd = ["elan", "run", toolchain, *args]
        path = os.pathsep.join(map(str, (work, ROOT / ".lake/build/lib/lean")))
        env = dict(os.environ, LEAN_PATH=path)
    if lean_threads is not None:
        env = dict(env or os.environ, LEAN_NUM_THREADS=str(lean_threads))
    result = subprocess.run(cmd, cwd=work or ROOT, stdin=stdin, stdout=stdout,
                            stderr=subprocess.PIPE, env=env, check=False)
    # In Lean 4.35 a misspelled export root can print a panic but exit zero.
    if result.returncode or result.stderr.strip():
        log = result.stderr or result.stdout or b"(no diagnostic)"
        raise RuntimeError(f"{args[0]} failed ({result.returncode}): {log.decode(errors='replace')[:2000]}")
    return result.stdout


def confirm(stream, requested):
    """Verify every root is present as a theorem in this exact lean4export stream."""
    meta = json.loads(next(stream))["meta"]
    if meta["format"]["version"] != "3.1.0":
        raise ValueError("unexpected lean4export format")
    missing = {tuple(name.split(".")) for name in requested}
    if not missing or len(missing) != len(requested):
        raise ValueError("expected distinct, nonempty theorem roots")
    components = {0: ()}
    for raw in stream:
        item = json.loads(raw)
        if "in" in item:
            index = item["in"]
            if index in components:
                raise ValueError(f"duplicate name index {index}")
            # Numeric name components are internal. Never conflate them with
            # strings, or the quoted name «a.b» with two separate components.
            path = None
            if "str" in item:
                atom = item["str"]
                parent = components[atom["pre"]]
                if parent is not None:
                    path = (*parent, atom["str"])
            components[index] = path
        if "thm" in item:
            missing.discard(components[item["thm"]["name"]])
    if missing:
        raise ValueError("missing theorem records: " + ", ".join(".".join(t) for t in sorted(missing)))


def replay(module, roots, work=None, *, bind=None):
    """Check that every requested theorem and its dependencies reach Nanoda."""
    with tempfile.TemporaryDirectory() as tmp:
        config = Path(tmp) / "nanoda.json"
        config.write_text(json.dumps(CONFIG), encoding="utf-8")
        with tempfile.TemporaryFile() as stream:
            invoke("leanexport", module, "--", *roots, stdout=stream, work=work)
            stream.seek(0)
            confirm(stream, roots)
            if bind is not None:
                stream.seek(0)
                bind(stream)
            stream.seek(0)
            result = invoke("nanoda_bin", str(config), stdin=stream, work=work).decode()
    match = re.search(r"Checked ([0-9]+) declarations with no errors", result)
    if not match or int(match[1]) < len(roots):
        raise RuntimeError(f"Incomplete Nanoda replay: {result[-1000:]}")
    return int(match[1])


def main():
    out = invoke("lean", "-DwarningAsError=true", "tests/ReplayRoots.lean")
    roots = sorted(out.decode().splitlines())
    if not roots or any(not name.startswith(MODULE + ".") for name in roots):
        raise SystemExit("expected fully qualified project theorem names")
    count = replay(MODULE, roots)
    print(f"{MODULE}: confirmed {len(roots)} theorem records including generated lemmas")
    print(f"Nanoda: Checked {count} declarations with no errors (including transitive dependencies)")


if __name__ == "__main__":
    main()

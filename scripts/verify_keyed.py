#!/usr/bin/env python3
"""Emit or verify an ordinary by-ID proof against JSON and optional original files."""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from pathlib import Path

if __package__:
    from .certify import generate
    from .replay import ROOT
else:
    from certify import generate
    from replay import ROOT


def _source(data, expected, candidates, id_column, column, candidate_id, candidate_column, batch_size):
    if expected is None:
        if candidates or any(x is not None for x in (id_column, column, candidate_id, candidate_column, batch_size)):
            raise ValueError("supply --expected for file verification")
        return None, None
    if not candidates or not id_column or not column:
        raise ValueError("file verification requires --candidate, --id and --column")
    if __package__:
        from . import keyed
    else:
        import keyed
    vectors, files = keyed.read_files(
        expected, candidates, id_column=id_column, column=column, candidate_id=candidate_id,
        candidate_column=candidate_column, batch_size=128 if batch_size is None else batch_size,
    )
    exported = keyed.snapshot_keyed(*vectors)
    if json.loads(data.decode()) != exported:
        raise ValueError("source mismatch: the ordered file columns do not reproduce the snapshot")
    reference = keyed._reference(*vectors, take_indices=True, tokens=False)
    return files, reference


def _take(path, order):
    import pyarrow as pa

    table = pa.ipc.open_file(pa.BufferReader(Path(path).read_bytes())).read_all()
    table.validate(full=True)
    if (table.column_names != ["candidate_row"] or table.column(0).type != pa.int64()
            or table.column(0).to_pylist() != order):
        raise ValueError("take mismatch: supplied candidate_row differs from the proved vector")


def verify(data, certificate, *, expected=None, candidates=None, id_column=None, column=None,
           candidate_id=None, candidate_column=None, batch_size=None, take=None):
    """Use None for certificate to emit. Supplied bytes are for comparison only."""
    files, reference = _source(data, expected, candidates, id_column, column,
                               candidate_id, candidate_column, batch_size)
    fresh, report, order = generate(data, by_id=True, files=files)
    if certificate is not None and fresh != certificate:
        raise ValueError("certificate mismatch: snapshot, source binding or proof changed")
    if reference is not None and (
        "invalid" in reference or reference["rows"] != report["diff"]["rows"]
        or reference["moved_count"] != report["moved_count"] or reference["take_indices"] != order
    ):
        raise ValueError("PyArrow.take disagrees with the certificate")
    if take is not None:
        _take(take, order)
    # Read no source code from the submitted proof. The native emitter uses only
    # fixed identifiers, numbers and typed buffers. The Python trailer is hex.
    run = subprocess.run(
        ["lake", "env", "lean", "--trust=0", "-DwarningAsError=true", "-j", "1",
         "-s", "65536", "--stdin"], check=False, input=fresh, cwd=ROOT, capture_output=True,
    )
    if run.returncode or run.stderr.strip() or b"sorryAx" in run.stdout:
        raise ValueError("Lean replay failed: " + (run.stdout + run.stderr).decode(errors="replace")[:1600])
    return fresh, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true", help="generate and check a new private proof")
    parser.add_argument("snapshot", type=Path)
    parser.add_argument("proof", type=Path)
    parser.add_argument("--expected", type=Path, help="original expected IPC, Feather or Parquet file")
    parser.add_argument("--candidate", dest="candidates", action="append", type=Path,
                        help="repeat once per original partition in order")
    parser.add_argument("--id", dest="id_column")
    parser.add_argument("--column")
    parser.add_argument("--candidate-id")
    parser.add_argument("--candidate-column")
    parser.add_argument("--batch-size", type=int)
    parser.add_argument("--take", type=Path, help="check the actual candidate_row Arrow IPC vector")
    args = parser.parse_args()
    try:
        data = args.snapshot.read_bytes()
        supplied = None if args.emit else args.proof.read_bytes()
        fresh, report = verify(
            data, supplied, expected=args.expected, candidates=args.candidates,
            id_column=args.id_column, column=args.column, candidate_id=args.candidate_id,
            candidate_column=args.candidate_column, batch_size=args.batch_size, take=args.take,
        )
        if args.emit:
            fd = os.open(args.proof, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
            with os.fdopen(fd, "wb") as out:
                out.write(fresh)
    except (OSError, ValueError, ImportError, LookupError, RuntimeError, TypeError,
            OverflowError, AttributeError) as error:
        print(f"verify_keyed: {error}", file=sys.stderr)
        return 2
    print(json.dumps(dict(verified=True, **report)))
    return 0 if report["matches"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

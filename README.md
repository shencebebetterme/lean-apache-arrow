# Lean Arrow

A checked model of Apache Arrow array slices. A single validation of the original
buffers supports any number of metadata-only slices. The resulting rows equal
the logical column with the same sequence of `drop` and `take` operations.

[Arrow.View.check_slice_decode](Arrow/View.lean) connects the executable check,
unchanged storage, recursive address bounds and decoded values. The model covers
Binary, LargeBinary, Boolean, signed and unsigned 8/16/32/64-bit integers, and
recursively nested List and LargeList. A nonzero array offset changes the bitmap
bit as well as the data or offsets address. A null list can hide many child rows.

Run `scripts/check.sh` with Lean 4.35.0 and Elan. The proofs use the Lean
standard library. Concrete examples include a bit crossing a byte boundary,
an empty value, a null with hidden bytes, a descending offset, and a sliced child.

This is a model of little-endian buffer snapshots following the
[Arrow Columnar Format](https://arrow.apache.org/docs/format/Columnar.html)
and [C Data Interface](https://arrow.apache.org/docs/format/CDataInterface.html).
Proofs concern Lean values. Native pointer identity, lifetimes, concurrent writes,
IPC parsing and the implementation of external runtimes are outside the claims.

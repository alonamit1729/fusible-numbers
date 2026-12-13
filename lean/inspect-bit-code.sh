#!/bin/sh
# Optional erased-code sanity check for the pinned 4.36 release.
set -eu
cd "$(dirname "$0")"
lake build
dir=$(mktemp -d)
trap 'rm -f "$dir"/*.c; rmdir "$dir"' EXIT
for m in Bits Register Queries BinaryInput Heap Flat Traversal Counted SinglePass; do
  lake env lean -c "$dir/$m.c" "Results/$m.lean"
done
python3 -B inspect_bit_code.py "$dir"

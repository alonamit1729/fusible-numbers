#!/bin/sh
# Requires the 4.36.0 distribution with leanexport and con-ron.
set -eu
cd "$(dirname "$0")"
lake build
dir=$(mktemp -d)
trap 'rm -f "$dir/roots.ndjson"; rmdir "$dir"' EXIT
set -- $(awk '$1=="#print" && $2=="axioms" {print $3}' Audit.lean)
test "$#" -eq 1011
echo "Exporting $# named proofs and their dependencies"
lake env leanexport Results -- "$@" > "$dir/roots.ndjson"
test -s "$dir/roots.ndjson"
lake env leanchecker --from-export "$dir/roots.ndjson"
lake env con-ron --verified --jobs=3 "$dir/roots.ndjson"

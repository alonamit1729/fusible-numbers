#!/bin/sh
# Run from any directory. A fresh clone starts without Lake build artifacts.
set -eu
cd "$(dirname "$0")/../lean"
sh verify.sh
work=$(mktemp -d)
trap 'rm -f "$work/proofs.ndjson"; rmdir "$work"' EXIT
set -- $(awk '$1=="#print" && $2=="axioms" {print $3}' Audit.lean)
test "$#" -gt 0
echo "Replaying all $# audited declarations and their dependencies"
lake env leanexport Results -- "$@" > "$work/proofs.ndjson"
test -s "$work/proofs.ndjson"
lake env leanchecker --from-export "$work/proofs.ndjson"
lake env con-ron --verified --jobs=3 "$work/proofs.ndjson"
sh audit-export.sh
echo "Combined replay and separate check of Pilot.conjecture71 passed."

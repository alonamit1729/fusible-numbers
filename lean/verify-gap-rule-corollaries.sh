#!/bin/sh
# Build, audit the direct proofs of Corollaries 3.6 and 3.7 (gaps and
# rounding) and replay all their named declarations.
# Requires the 4.36.0 distribution with leanexport and con-ron.
set -eu
cd "$(dirname "$0")"
lake build
log=$(mktemp)
dir=$(mktemp -d)
trap 'rm -f "$log" "$dir/roots.ndjson"; rmdir "$dir"' EXIT
lake env lean GapRuleCorollariesAudit.lean >"$log" || { cat "$log"; exit 1; }
cat "$log"
count=$(grep -c '^#print axioms ' GapRuleCorollariesAudit.lean)
test "$count" -eq 44
test "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' "$log")" -eq 42
test "$(grep -c 'does not depend on any axioms$' "$log")" -eq 2
grep -q '^Named declarations: 44$' "$log"
grep -q '^Named theorems: 38$' "$log"
grep -q '^Declarations used from the rest of the repository: 87$' "$log"
grep -q '^PASS: listed repository dependencies and standard axioms only\.$' "$log"
lake env lean GapRuleCorollariesExamples.lean
echo "Examples passed."
roots=$(sed -n 's/^#print axioms //p' GapRuleCorollariesAudit.lean)
echo "Export of the 44 named declarations with their dependencies"
# shellcheck disable=SC2086
lake env leanexport Results -- $roots > "$dir/roots.ndjson"
test -s "$dir/roots.ndjson"
lake env leanchecker --from-export "$dir/roots.ndjson"
lake env con-ron --verified --jobs=3 "$dir/roots.ndjson"
echo "Gap rule corollaries audit passed: 44 declarations, all replayed."

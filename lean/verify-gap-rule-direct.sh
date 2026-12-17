#!/bin/sh
# Build, audit the direct proofs of Section 3 (wall lemma, dichotomy,
# structure theorem) and replay the main ones.
# Requires the 4.36.0 distribution with leanexport and con-ron.
set -eu
cd "$(dirname "$0")"
lake build
log=$(mktemp)
dir=$(mktemp -d)
trap 'rm -f "$log" "$dir/roots.ndjson"; rmdir "$dir"' EXIT
lake env lean GapRuleDirectAudit.lean >"$log" || { cat "$log"; exit 1; }
cat "$log"
count=$(grep -c '^#print axioms ' GapRuleDirectAudit.lean)
test "$count" -eq 15
test "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' "$log")" -eq "$count"
test "$(grep -c 'depends on axioms\|does not depend on any axioms' "$log")" -eq "$count"
grep -q '^Named declarations: 71$' "$log"
grep -q '^Named theorems: 63$' "$log"
grep -q '^PASS: listed repository dependencies and standard axioms only\.$' "$log"
roots=
for name in unique_direct wall dichotomy all_not_isolated gap_from_isolated \
    first_unit_direct integer_limit ordered_union outside_gap cut_gap \
    structure_local wall_structure isolated_rule; do
  roots="$roots ENX.GapRule.Direct.$name"
done
echo "Export of the main theorems of Section 3 with their dependencies"
# shellcheck disable=SC2086
lake env leanexport Results -- $roots > "$dir/roots.ndjson"
test -s "$dir/roots.ndjson"
lake env leanchecker --from-export "$dir/roots.ndjson"
lake env con-ron --verified --jobs=3 "$dir/roots.ndjson"
echo "Direct gap rule audit passed: 71 declarations, replay of 13 main theorems."

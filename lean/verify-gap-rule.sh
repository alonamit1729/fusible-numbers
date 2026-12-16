#!/bin/sh
# Build, audit the axioms of the gap-rule theorems and replay the main ones.
# Requires the 4.36.0 distribution with leanexport and con-ron.
set -eu
cd "$(dirname "$0")"
lake build
log=$(mktemp)
dir=$(mktemp -d)
trap 'rm -f "$log" "$dir/roots.ndjson"; rmdir "$dir"' EXIT
lake env lean GapRuleAudit.lean >"$log" || { cat "$log"; exit 1; }
cat "$log"
count=$(grep -c '^#print axioms ' GapRuleAudit.lean)
test "$count" -eq 13
test "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' "$log")" -eq "$count"
test "$(grep -c 'depends on axioms\|does not depend on any axioms' "$log")" -eq "$count"
for name in gap_rule gap_rule_exists gap_rule_levels M_eq_fusible M_eq_model; do
  root=ENX.GapRule.$name
  echo "Separate single-root export of $root"
  lake env leanexport Results -- "$root" > "$dir/roots.ndjson"
  test -s "$dir/roots.ndjson"
  lake env leanchecker --from-export "$dir/roots.ndjson"
  lake env con-ron --verified --jobs=3 "$dir/roots.ndjson"
  echo "$root replay passed."
done
echo "Gap rule audit passed for all $count named declarations."

#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
lake build
lake env lean Halving.lean
lake env lean Examples.lean
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean Audit.lean >"$log" || { cat "$log"; exit 1; }
cat "$log"
# Every named root must occur exactly once and use only the standard whitelist.
awk '
FNR==NR && $1=="#print" && $2=="axioms" {if (want[$3]++) exit 1; count++; next}
FNR==NR {next}
/does not depend on any axioms$/ {
  name=substr($1,2,length($1)-2)
  if (!(name in want) || found[name]++) exit 1
  total++; empty++
}
/depends on axioms:/ {
  name=substr($1,2,length($1)-2)
  if (!(name in want) || found[name]++) exit 1
  if ($0 !~ /depends on axioms: \[propext(, Classical.choice)?(, Quot.sound)?\]$/) exit 1
  total++
}
END {if (empty != 8 || total != count || count != 722) exit 1}
' Audit.lean "$log"
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$log")" -eq 645
test "$(grep -Fxc "'ENX.Scan.visits_le' depends on axioms: [propext, Quot.sound]" "$log")" -eq 1
echo "Audit passed for all 722 named declarations."

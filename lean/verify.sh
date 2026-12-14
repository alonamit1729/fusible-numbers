#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
lake build
lake env lean Halving.lean
lake env lean Examples.lean
lake env lean DenseExamples.lean
lake env lean JumpExamples.lean
lake env lean StarExamples.lean
lake env lean QuickExamples.lean
lake env lean RunExamples.lean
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
END {if (empty != 13 || total != count || count != 1011) exit 1}
' Audit.lean "$log"
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$log")" -eq 905
test "$(grep -Fxc "'ENX.Scan.visits_le' depends on axioms: [propext, Quot.sound]" "$log")" -eq 1
test "$(grep -Fxc "'ENX.Sharing.Emit.bill_mono' depends on axioms: [propext, Quot.sound]" "$log")" -eq 1
for name in ENX.Pay.normal ENX.Pay.child ENX.Pay.phase ENX.Pay.restart ENX.Stretch.Last.valid ENX.Stretch.Last.lower ENX.Stretch.Context.id ENX.Stretch.put_top ENX.Ord.Near.lt ENX.Sharing.Emit.links_live ENX.Sharing.Emit.links_dead ENX.Scan.Flat.Packed.bound_mono ENX.Scan.Flat.Packed.fib_step; do
  test "$(grep -Fxc "'$name' does not depend on any axioms" "$log")" -eq 1
done
echo "Audit passed for all 1011 named declarations."

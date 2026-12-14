#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for root in Flat.Fast.algorithms Flat.Jump.cached Flat.Jump.algorithms Flat.Jump.walk_fits Flat.Jump.allowance_le miss_spectrum denominator_test; do
  lake env leanexport Results -- "ENX.Scan.$root" > "$d/$root"
done
python3 -B - "$d" <<'PY'
import sys
from inspect_bounds import inspect,require
def check(root,want,ban=''):
    e=inspect(sys.argv[1]+'/'+root)
    print(root,len(e))
    require(e,'ENX.Scan.'+root+' '+' '.join('ENX.Scan.'+x for x in want.split()),
      'Pilot.closure_of_conjecture ENX.Sharing. ENX.Scan.Flat.sharp_list '+ban)
fast='Flat.Fast.skip_mem Flat.strict_hole Flat.Fast.spec Flat.Fast.canSkip Flat.bill'
jump='Flat.Jump.insert Flat.Jump.save Flat.Jump.hop Flat.Jump.untilStop Flat.Jump.tariff Flat.Jump.tick Flat.Jump.walk'
check('Flat.Fast.algorithms',fast+' Flat.Fast.runFast Flat.Counted.solve_eq'+' Flat.short_reads','ENX.Scan.Flat.Jump.')
check('Flat.Jump.cached',jump+' Flat.Fast.canSkip Flat.bill','ENX.Scan.Flat.Fast.runFast ENX.Scan.Flat.Counted.solve ENX.Scan.Flat.Counted.execute')
check('Flat.Jump.algorithms',fast+' '+jump+' Flat.Jump.cached Flat.Jump.insert_eq Flat.Jump.walk_cost Flat.Jump.walk_eq Flat.Jump.price Flat.Jump.bound',
 'ENX.Scan.Flat.Fast.runFast ENX.Scan.Flat.Counted.execute ENX.Scan.Flat.Counted.solve')
check('Flat.Jump.walk_fits','Flat.Jump.memo_fits Flat.Jump.chase_fits Flat.Jump.walk_eq Flat.short_rows')
check('Flat.Jump.allowance_le','Flat.Jump.calls Flat.Jump.calls_le Flat.allocated Flat.Jump.tariff','ENX.Scan.Flat.Jump.algorithms')
check('miss_spectrum','bracket least_depth miss_lt gap_depth strict_ok','ENX.Scan.Flat.Jump. ENX.Scan.Flat.Fast. ENX.Scan.Flat.Counted. ENX.Ord.')
check('denominator_test','miss_lt answer_precision strict_ok','ENX.Scan.Flat.Jump. ENX.Scan.Flat.Fast. ENX.Scan.Flat.Counted. ENX.Ord.')
PY

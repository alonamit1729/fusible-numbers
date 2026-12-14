#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for root in work_linear Flat.dense_prefix Flat.Counted.algorithms_quintic Flat.quintic_lower Flat.sharp_list; do
  lake env leanexport Results -- "ENX.Scan.$root" > "$d/$root"
done
python3 -B - "$d" <<'PY'
import sys
from inspect_bounds import inspect,require
def check(root,want,ban=''):
    e=inspect(sys.argv[1]+'/'+root)
    print(root,len(e))
    require(e,'ENX.Scan.'+root+' '+' '.join('ENX.Scan.'+x for x in want.split()),
      'Pilot.closure_of_conjecture ENX.Search. ENX.Ord. ENX.Cuts. ENX.Rank. '+ban)
upper='Flat.cost_square Flat.visits_quartic Flat.bit_quintic Flat.quintic work_linear carry_conservation'
lower='Flat.dense_prefix Flat.allocation_depth Flat.scan_depth Flat.dense_input Flat.dense_path Flat.dense_price'
model='Flat.Counted.execute Flat.Counted.execute_eq Flat.Counted.scan_eq Flat.Counted.append_eq Flat.visits Flat.writes Flat.bill Flat.lengthIn'
check('work_linear','work carry_conservation request_ok','ENX.Scan.Flat. ENX.Scan.work_le')
check('Flat.dense_prefix','Flat.cost Flat.allocated_meter Flat.allocation_depth Flat.scan_depth Flat.link_drop',
 'ENX.Scan.Flat.quintic ENX.Scan.work_linear ENX.Scan.Flat.Counted.')
check('Flat.Counted.algorithms_quintic',model+' '+upper,'ENX.Scan.Flat.dense ENX.Scan.Flat.quintic_lower')
check('Flat.quintic_lower',model+' '+lower,'ENX.Scan.Flat.quintic. ENX.Scan.Flat.dense_member ENX.Scan.work_linear ENX.Scan.Flat.bit_quintic')
check('Flat.sharp_list',model+' '+upper+' '+lower+' Flat.Counted.algorithms_quintic Flat.quintic_lower Flat.dense_member')
PY

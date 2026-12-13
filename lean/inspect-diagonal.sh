#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for root in Stretch.one_shift grid_level diagonal_cut Ord.fast_multiple Stretch.additive grid_additive; do
  lake env leanexport Results -- "ENX.$root" > "$d/$root"
done
python3 -B - "$d" <<'PY'
import sys
from inspect_bounds import inspect,require
def check(root,want,ban):
    e=inspect(sys.argv[1]+'/'+root)
    print(root,len(e))
    require(e,'ENX.'+root+' '+want,'Pilot.closure_of_conjecture '+ban)
new='ENX.Stretch.Rich.amplify ENX.Stretch.Copy.relay ENX.Stretch.Copy.enterShell ENX.Stretch.Copy.liftLimit ENX.Stretch.Pays.step ENX.Stretch.Pays.height ENX.Stretch.towers ENX.Ord.skip Pilot.modelClosure'
old='ENX.Stretch.Rich.pays ENX.Stretch.direct_lower ENX.Stretch.diagonal_height ENX.Stretch.height_lower ENX.Stretch.approach ENX.Scan. ENX.Cuts. ENX.inverse_gap_lower'
check('Stretch.one_shift',new+' ENX.wall_exact ENX.Stretch.wall_double',
 old+' ENX.Rank. ENX.Ord.charge ENX.hardy_upper ENX.inverse_gap ENX.largest_gap ENX.integer_chain ENX.tip_upper')
check('grid_level',new+' ENX.tip_upper ENX.Rank.profile ENX.Ord.charge',
 old+' ENX.largest_gap ENX.integer_chain ENX.Stretch.one_shift')
check('diagonal_cut',new+' ENX.one_shift_bounds ENX.strict_reciprocal ENX.Ord.fast_multiple ENX.largest_gap_upper ENX.Stretch.diag_mono ENX.Ord.diagonal ENX.Ord.fast ENX.spacing ENX.integerPoint',old)
check('Ord.fast_multiple','ENX.Ord.fast ENX.Ord.F_one ENX.Ord.skip','Pilot. ENX.Rank. ENX.spacing ENX.Stretch.Rich ENX.largest_gap')
add='ENX.Stretch.Rich.linear ENX.Stretch.Copy.firstChild ENX.Ord.retain ENX.Ord.tower_child_norm ENX.Stretch.exact_shell ENX.Stretch.unitPass ENX.Stretch.Rich.amplify ENX.Stretch.Pays.height'
check('Stretch.additive',add,old+' ENX.tip_upper ENX.Ord.charge ENX.Rank. ENX.Stretch.transfer ENX.grid_level ENX.largest_gap')
check('grid_additive',add+' ENX.tip_upper ENX.Rank.profile ENX.Ord.charge',old+' ENX.Stretch.transfer ENX.largest_gap')
PY

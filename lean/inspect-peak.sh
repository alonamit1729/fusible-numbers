#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for root in Stretch.diagonal_height closed_grid_minimum grid_gap_bounds Scan.Flat.last_query two_shift_bounds; do
  lake env leanexport Results -- "ENX.$root" > "$d/$root"
done
python3 -B - "$d" <<'PY'
import sys
from inspect_bounds import inspect,require
def check(root,want,ban):
    e=inspect(sys.argv[1]+'/'+root)
    print(root,len(e))
    require(e,'ENX.'+root+' '+want,'Pilot.closure_of_conjecture '+ban)
check('Stretch.diagonal_height',
 'ENX.Stretch.direct_lower ENX.Stretch.Rich.pays ENX.Stretch.Pays.step ENX.Stretch.Pays.bands ENX.Stretch.Pays.jump Pilot.Digit.nested Pilot.Digit.run_limit ENX.wall_exact ENX.Ord.H_mono ENX.Ord.fast_eq ENX.Stretch.towers Pilot.modelClosure',
 'ENX.Stretch.fast_lower ENX.Stretch.height_lower ENX.Stretch.approach ENX.Ord.charge ENX.Rank. ENX.Cuts. ENX.Scan. ENX.hardy_upper ENX.inverse_gap ENX.largest_gap ENX.tip_upper ENX.grid_minimum ENX.integer_chain')
check('closed_grid_minimum',
 'ENX.grid_minimum ENX.tip_strict ENX.coarse_cap ENX.wall_exact ENX.tip_two Pilot.Digit.keep_one_coarse ENX.spacing',
 'ENX.Ord. ENX.Rank. ENX.Scan. ENX.Cuts. ENX.largest_gap')
check('grid_gap_bounds',
 'ENX.tip_strict ENX.tip_upper ENX.tip_target ENX.tip_chain ENX.Stretch.approach ENX.Stretch.exact_shell ENX.Ord.charge ENX.Rank.profile ENX.height_upper',
 'ENX.Stretch.direct_lower ENX.hardy_upper ENX.inverse_gap ENX.largest_gap')
check('Scan.Flat.last_query',
 'ENX.Scan.Flat.halt ENX.Scan.peak_precision ENX.Scan.miss_precision ENX.Scan.answer_precision ENX.tip_strict',
 'ENX.Ord. ENX.Rank. ENX.Cuts.')
check('two_shift_bounds',
 'ENX.Stretch.diagonal_height ENX.Stretch.reciprocal ENX.largest_gap_upper ENX.Ord.fast ENX.Ord.diagonal ENX.Ord.charge ENX.Rank.profile',
 'ENX.Stretch.fast_lower ENX.Stretch.height_lower ENX.Stretch.approach ENX.Scan. ENX.Cuts.')
PY

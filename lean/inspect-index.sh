#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for root in Ord.H_strict gap_input_cut narrow_band index_cut finite_counter third_wall second_wall; do
  lake env leanexport Results -- "ENX.$root" > "$d/$root"
done
python3 -B - "$d" <<'PY'
import sys
from inspect_bounds import inspect,require
def check(root,want,ban):
    e=inspect(sys.argv[1]+'/'+root)
    print(root,len(e))
    require(e,'ENX.'+root+' '+want,'Pilot.closure_of_conjecture ENX.Scan. ENX.Search. ENX.Sharing. ENX.Cuts. '+ban)
check('Ord.H_strict','ENX.Ord.near_step ENX.Ord.near_visit ENX.Ord.near_down ENX.Ord.H ENX.Ord.down ENX.Ord.wf',
  'Pilot. ENX.Ord.H_mono ENX.Ord.fast ENX.Rank. ENX.Stretch. ENX.largest_gap')
upper='ENX.input_two ENX.Ord.tower_jump ENX.Ord.two_steps ENX.Ord.double_input ENX.carry_gap ENX.grid_pair ENX.grid_reserve ENX.Ord.charge ENX.Rank.profile ENX.wall_exact'
lower='ENX.Stretch.additive ENX.Stretch.Rich.linear ENX.Stretch.Rich.amplify'
wall='Pilot.modelClosure ENX.spacing ENX.integerPoint'
old='ENX.diagonal_cut ENX.one_shift_bounds ENX.largest_gap_upper ENX.inverse_gap ENX.hardy_upper ENX.tip_upper ENX.strict_reciprocal'
check('gap_input_cut',upper+' '+wall+' ENX.Ord.fast_one_arg ENX.largest_gap ENX.Stretch.one_shift',old)
check('narrow_band',upper+' '+lower+' '+wall+' ENX.successor_two ENX.lower_wall',old)
check('index_cut',upper+' '+lower+' '+wall+' ENX.narrow_band ENX.Ord.H_strict ENX.Ord.compare_fast ENX.index_below ENX.index_above',old)
check('finite_counter',wall+' ENX.Ord.finite_large ENX.Ord.H_strict',old+' ENX.index_cut ENX.Rank. ENX.Ord.charge')
check('third_wall',upper+' '+lower+' '+wall+' ENX.omega_two ENX.height_two Pilot.Digit.second_unit',old+' ENX.successor_two')
check('second_wall',wall+' ENX.height_two Pilot.Digit.second_unit ENX.Ord.F_two ENX.tip_height_one',old+' ENX.Rank. ENX.Ord.charge')
PY

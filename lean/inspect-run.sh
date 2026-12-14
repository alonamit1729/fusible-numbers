#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
for name in no_quadratic receipt round_reserve; do
  lake env leanexport Results -- "ENX.Scan.Flat.Quick.$name" >"$dir/$name"
done
python3 -B - "$dir" <<'PY'
import sys
from inspect_bounds import inspect,require
Q='ENX.Scan.Flat.Quick.'
for key,needed,other in [
    ('no_quadratic','family long_price path suffix grow compare_log',
    'ENX.tip_height_one ENX.Scan.Flat.allocation ENX.Scan.Flat.Jump.tick_cost ENX.Scan.Flat.Packed.budget ENX.Scan.Flat.idxWidth'),
    ('receipt','choose_balance grid_balance strict_balance finish_balance scanRounds',
    'ENX.Binary.Stein.exact_cost ENX.Binary.Stein.round_count'),
    ('round_reserve','scanRounds wide','ENX.Binary.Stein.round_count')]:
    d=inspect(sys.argv[1]+'/'+key)
    require(d,' '.join(Q+name for name in [key,'run']+needed.split())+' '+other,
      'Pilot.closure_of_conjecture ENX.Scan.Flat.Packed.sharp ENX.Scan.Flat.Quick.exponent ENX.Scan.Flat.Quick.superquadratic ENX.Scan.Flat.Quick.bound ENX.Scan.Flat.Quick.majorant ENX.Scan.Flat.Quick.separation')
PY

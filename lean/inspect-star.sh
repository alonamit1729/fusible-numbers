#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for name in Mesh.cutoff Scan.Flat.Star.cached Scan.Flat.Star.algorithms Scan.Flat.Packed.algorithms Scan.Flat.Packed.storage Scan.Fibres.exact_count Scan.Flat.Packed.sharp Scan.Flat.Packed.live_width Scan.Flat.Packed.small_output; do
  lake env leanexport Results -- "ENX.$name" >"$d/$name"
done
python3 -B - "$d" <<'PY'
import sys
from inspect_bounds import inspect,require
def check(name,need,ban):
    decl=inspect(sys.argv[1]+'/'+name)
    print(name,len(decl))
    require(decl,'ENX.'+name+' '+' '.join('ENX.'+n for n in need.split()),
      'Pilot.closure_of_conjecture ENX.Sharing. ENX.Scan.Flat.Counted.execute '+ban)
check('Mesh.cutoff','Mesh.depth','ENX.Ord. ENX.Mesh.start ENX.Scan. Pilot.')
check('Scan.Flat.Star.cached','Mesh.cutoff Scan.Flat.Jump.solve Scan.Flat.Jump.insert Scan.Flat.Jump.hop Scan.Flat.Star.canSkip','ENX.Ord. ENX.Mesh.start ENX.Scan.Flat.Jump.cached')
check('Scan.Flat.Star.algorithms','Scan.Flat.Star.cached Scan.Flat.Star.walk_cost Mesh.cutoff_ok Mesh.reservoir Stretch.sharp_wall Ord.tower_double Scan.Flat.strict_hole Scan.Flat.Star.bound','ENX.Scan.Flat.Packed.')
check('Scan.Flat.Packed.algorithms','Scan.Flat.Jump.cached Scan.Flat.Jump.event_bound Scan.Flat.Packed.runPacked Scan.Flat.Packed.visits Scan.Flat.idxWidth Scan.Flat.Packed.amount Scan.Flat.Packed.log_cube','ENX.Scan.Flat.Star. ENX.Scan.Flat.Jump.price ENX.Scan.Flat.Jump.algorithms')
check('Scan.Flat.Packed.storage','Scan.Flat.width_ok Scan.Flat.Jump.memo_fits Scan.Flat.Packed.jobOK Scan.Flat.Jump.cursor_eq','ENX.Scan.Flat.Packed.algorithms')
check('Scan.Fibres.exact_count','Scan.Fibres.Lists Scan.Fibres.interior Scan.Fibres.odd_den Scan.Fibres.even_den Scan.Fibres.on_grid Scan.strict_ok','ENX.Ord. ENX.Scan.Flat.Jump. ENX.Scan.Flat.Star.')
check('Scan.Flat.Packed.sharp','Scan.Flat.Packed.small_output Scan.Flat.Packed.price Scan.Flat.Packed.budget Scan.Flat.Packed.runPacked Scan.Flat.Packed.long_divisions Binary.euclid Binary.divide Scan.Flat.Packed.answers','ENX.Scan.Flat.Star.')
check('Scan.Flat.Packed.live_width','Scan.Flat.Packed.storage Scan.Flat.Fast.spec Scan.Flat.Jump.choice_eq Scan.Flat.Packed.runPacked','ENX.Scan.Flat.Packed.sharp')
check('Scan.Flat.Packed.small_output','Scan.Flat.Packed.reduced Scan.Flat.Packed.long_divisions Scan.Flat.Packed.ratio Scan.Flat.Packed.answers Scan.Flat.Packed.runPacked','ENX.Scan.Flat.Packed.majorant ENX.Scan.Flat.Packed.price ENX.Scan.Flat.Packed.algorithms')
PY

#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for root in Mesh.one_hole Mesh.inverse_band Mesh.translate_iff Sharing.Emit.adaptive_ok Sharing.direct_ok Sharing.smaller_certificate; do
  lake env leanexport Results -- "ENX.$root" > "$d/$root"
done
python3 -B - "$d" <<'PY'
import sys
from inspect_bounds import inspect,require
def test(root,want,ban):
    e=inspect(sys.argv[1]+'/'+root)
    print(root,len(e))
    require(e,'ENX.'+root+' ENX.Mesh.start ENX.Mesh.start_iff ENX.Scan.member_iff '+want,
        'Pilot.closure_of_conjecture ENX.Sharing.packed ENX.Search. '+ban)
ordinary='ENX.Ord. ENX.Rank. ENX.Cuts. '
tail='ENX.Mesh.exact_tail ENX.Mesh.full_iff ENX.Mesh.first_step Pilot.Digit.Gap.grid Pilot.modelClosure '
test('Mesh.one_hole',tail,ordinary+'ENX.Sharing.')
test('Mesh.translate_iff',tail,ordinary+'ENX.Sharing.')
test('Mesh.inverse_band','ENX.input_two ENX.Stretch.one_shift ENX.Ord.fast ENX.Ord.diagonal','ENX.Sharing.')
emit='ENX.Sharing.Emit.reduceAt_ok ENX.Sharing.Emit.works ENX.Sharing.Emit.local_ok ENX.Sharing.Exec.gate ENX.F '
test('Sharing.Emit.adaptive_ok',tail+emit+'ENX.Sharing.Emit.Useful ENX.Sharing.Emit.shrink_ok',
    ordinary+'ENX.Sharing.shortest ENX.Sharing.seek ENX.Sharing.deepen ENX.Sharing.Emit.generate')
opt='ENX.Sharing.direct ENX.Sharing.exactPlan_ok ENX.Sharing.Optimal.ray ENX.Sharing.deepen_ok ENX.Sharing.Exec.tradeoff ENX.Sharing.Optimal '
test('Sharing.direct_ok',tail+emit+opt,ordinary+'ENX.Sharing.shortest ENX.Sharing.probe ENX.Sharing.check')
test('Sharing.smaller_certificate',tail+emit+opt+'ENX.Sharing.direct_ok ENX.Sharing.check_sound ENX.Sharing.Within',
    ordinary+'ENX.Sharing.shortest ENX.Sharing.probe ENX.Sharing.certificate_iff')
PY

#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
for root in Emit.charge Emit.adaptive_quadratic Emit.code_quadratic Optimal.quadratic tight_ok quadratic_certificate; do
  lake env leanexport Results -- "ENX.Sharing.$root" > "$d/$root"
done
python3 -B - "$d" <<'PY'
import sys
from inspect_bounds import inspect,require
def test(root,want,ban):
    e=inspect(sys.argv[1]+'/'+root)
    print(root,len(e))
    require(e,'ENX.Sharing.'+root+' '+want,
        'Pilot.closure_of_conjecture ENX.Sharing.packed ENX.Search. ENX.Ord. ENX.Rank. ENX.Cuts. ENX.Sharing.shortest ENX.Sharing.probe ENX.Sharing.direct '+ban)
charge='ENX.Sharing.Emit.charge ENX.Sharing.Emit.Charge ENX.Sharing.Emit.links ENX.Sharing.Emit.carry_charge ENX.Sharing.Emit.prepare_ok ENX.Scan.append '
test('Emit.charge',charge,'ENX.Sharing.Emit.ledger ENX.Sharing.Emit.adaptive ENX.Sharing.Emit.code ENX.Sharing.seek')
gen=charge+'ENX.Sharing.Emit.ledger ENX.Sharing.Emit.local_bound ENX.Sharing.Emit.move_bound ENX.Sharing.Emit.works ENX.Sharing.Exec.gate ENX.Mesh.exact_tail ENX.F Pilot.modelClosure '
test('Emit.adaptive_quadratic',gen+'ENX.Sharing.Emit.adaptive ENX.Sharing.Emit.shrink_ok ENX.Sharing.overhead_bounds','ENX.Sharing.seek ENX.Sharing.deepen')
test('Emit.code_quadratic',gen+'ENX.Sharing.Emit.code ENX.Sharing.Emit.generate ENX.Sharing.Emit.bill_simple','ENX.Sharing.Emit.adaptive ENX.Sharing.Emit.reduceAt ENX.Sharing.seek')
test('Optimal.quadratic',gen+'ENX.Sharing.Exec.start_bound ENX.Sharing.Optimal ENX.Sharing.Exec.tradeoff','ENX.Sharing.deepen ENX.Sharing.tight')
opt=gen+'ENX.Sharing.Optimal.tail ENX.Sharing.Optimal.quadratic ENX.Sharing.tight ENX.Sharing.Optimal.ray ENX.Sharing.deepen_ok ENX.Sharing.Exec.tradeoff ENX.Sharing.Optimal '
test('tight_ok',opt,'ENX.Sharing.check')
test('quadratic_certificate',opt+'ENX.Sharing.tight_ok ENX.Sharing.check_sound ENX.Sharing.Within',
    'ENX.Sharing.certificate_iff ENX.Sharing.smaller_certificate')
PY

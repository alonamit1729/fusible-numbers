#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
dir=$(mktemp -d)
trap 'rm -f "$dir/code.ndjson"; rmdir "$dir"' EXIT
for root in ENX.Sharing.Grid.meter ENX.Sharing.Grid.bounded_verifier; do
  echo "Inspecting $root"
  lake env leanexport Results -- "$root" > "$dir/code.ndjson"
  python3 -B - "$dir/code.ndjson" "$root" <<'PY'
import sys
from inspect_bounds import inspect, require
d=inspect(sys.argv[1])
common='ENX.Sharing.Grid.meter ENX.Sharing.Grid.execute ENX.Sharing.Grid.lookup ENX.Sharing.Grid.unpack ENX.Sharing.Grid.take ENX.Sharing.Grid.finish ENX.Binary.reduce ENX.Binary.times ENX.Binary.plus'
if sys.argv[2].endswith('.meter'):
    require(d,common,'ENX.Sharing.packed ENX.Sharing.shortest ENX.Sharing.seek ENX.Sharing.Emit.replay ENX.Sharing.check ENX.Scan.member Pilot.modelClosure ENX.Sharing.Grid.verify')
else:
    require(d,common+' ENX.Sharing.Grid.bounded_verifier ENX.Sharing.Grid.language ENX.Sharing.Grid.meter_ok ENX.Sharing.Grid.cost_bound ENX.Sharing.Grid.run_exact ENX.Sharing.Grid.verify_eq ENX.Sharing.certificate_iff ENX.Sharing.Within ENX.Sharing.Exec.gate ENX.Sharing.packed_ok ENX.Sharing.save_gate Pilot.modelClosure ENX.Search.size','ENX.Ord. ENX.Rank. ENX.Cuts. ENX.Search.Run Pilot.closure_of_conjecture')
    assert all(x.startswith('ENX.Search.size') for x in d if x.startswith('ENX.Search.'))
PY
done
lake env leanchecker --from-export "$dir/code.ndjson"
lake env con-ron --verified --jobs=3 "$dir/code.ndjson"

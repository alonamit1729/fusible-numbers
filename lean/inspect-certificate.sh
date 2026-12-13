#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
dir=$(mktemp -d)
trap 'rm -f "$dir/code.ndjson"; rmdir "$dir"' EXIT
lake env leanexport Results -- ENX.Sharing.certificate_iff > "$dir/code.ndjson"
python3 -B - "$dir/code.ndjson" <<'PY'
import sys
from inspect_bounds import inspect, require
d=inspect(sys.argv[1])
require(d, 'ENX.Sharing.certificate_iff ENX.Sharing.Within ENX.Sharing.check ENX.Sharing.fits ENX.Sharing.Emit.replay_exact ENX.Sharing.packed_ok ENX.Sharing.Optimal.ray ENX.Sharing.save_gate ENX.Sharing.Exec.gate ENX.Sharing.probe ENX.Sharing.shortest_correct ENX.Scan.member_iff Pilot.modelClosure',
 'ENX.Ord. ENX.Rank. ENX.Cuts. ENX.Search. Pilot.closure_of_conjecture')
PY
lake env leanchecker --from-export "$dir/code.ndjson"
lake env con-ron --verified --jobs=3 "$dir/code.ndjson"

#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
dir=$(mktemp -d)
trap 'rm -f "$dir/circuit.ndjson"; rmdir "$dir"' EXIT
lake env leanexport Results -- ENX.Sharing.small_program > "$dir/circuit.ndjson"
python3 -B - "$dir/circuit.ndjson" <<'PY'
import sys
from inspect_bounds import inspect, require
d=inspect(sys.argv[1])
require(d, 'ENX.Sharing.small_program ENX.Sharing.shared_code ENX.Sharing.Exec ENX.Sharing.Exec.gate ENX.Sharing.Exec.bounds ENX.Sharing.compile ENX.Sharing.shared_representation ENX.Sharing.works ENX.Sharing.Back.isolatedStep ENX.Sharing.Uses.direct ENX.Sharing.prepare ENX.Scan.append ENX.Scan.scan ENX.Scan.wide_unit ENX.F Pilot.modelClosure',
 'ENX.Rank. ENX.Cuts. ENX.Ord. ENX.Scan.Flat. ENX.Search. Pilot.closure_of_conjecture')
PY

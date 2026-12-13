#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
dir=$(mktemp -d)
trap 'rm -f "$dir/code.ndjson"; rmdir "$dir"' EXIT
lake env leanexport Results -- ENX.Sharing.Emit.code_ok > "$dir/code.ndjson"
python3 -B - "$dir/code.ndjson" <<'PY'
import sys
from inspect_bounds import inspect, require
d=inspect(sys.argv[1])
require(d, 'ENX.Sharing.Emit.code_ok ENX.Sharing.Emit.code ENX.Sharing.Emit.generate_ok ENX.Sharing.Emit.generate ENX.Sharing.Emit.trim_ok ENX.Sharing.Emit.prepare_ok ENX.Sharing.Emit.Route.copy_ok ENX.Sharing.Emit.works ENX.Sharing.Emit.replay_exact ENX.Sharing.Emit.Useful ENX.Sharing.Exec ENX.Sharing.Exec.gate ENX.Scan.member_iff ENX.Scan.append ENX.F Pilot.modelClosure',
 'ENX.Sharing.shortest ENX.Sharing.seek ENX.Sharing.small_program ENX.Sharing.shared_code ENX.Sharing.shared_representation ENX.Ord. ENX.Rank. ENX.Cuts. ENX.Search. Pilot.closure_of_conjecture')
PY
lake env leanchecker --from-export "$dir/code.ndjson"
lake env con-ron --verified --jobs=3 "$dir/code.ndjson"

#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
dir=$(mktemp -d)
trap 'rm -f "$dir/export"; rmdir "$dir"' EXIT
for root in peak_program shortest_correct; do
    lake env leanexport Results -- ENX.Sharing."$root" > "$dir/export"
    python3 -B - "$dir/export" "$root" <<'PY'
import sys
from inspect_bounds import inspect,require
d = inspect(sys.argv[1])
prefix = 'ENX.Sharing.'
common = 'ENX.Ord. ENX.Cuts. ENX.Search. ENX.Rank. Pilot.closure_of_conjecture'
if sys.argv[2]=="peak_program":
    require(d,' '.join(prefix+s for s in 'peak_program peakCode sharp_cap Exec.frontier Exec.envelope Exec.gate zig_off zig_code Optimal'.split()),
            common+' ENX.Sharing.shortest ENX.Sharing.small_program Pilot.modelClosure')
else:
    require(d,' '.join(prefix+s for s in 'shortest_correct Exec.gate Exec.tradeoff shortest seek trySize_iff next_gate small_program'.split())+' ENX.Scan.member_iff ENX.F Pilot.modelClosure',common)
PY
done

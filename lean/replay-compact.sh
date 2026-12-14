#!/bin/sh
# Requires the 4.36.0 distribution with leanexport and con-ron.
set -eu
cd "$(dirname "$0")"
lake build
dir=$(mktemp -d)
trap 'rm -f "$dir/roots.ndjson"; rmdir "$dir"' EXIT
for root in ENX.Scan.Flat.Quick.Compact.sharp; do
  echo "Separate single-root export of $root"
  lake env leanexport Results -- "$root" > "$dir/roots.ndjson"
  test -s "$dir/roots.ndjson"
  python3 -B - "$dir/roots.ndjson" <<'PYTHON'
from inspect_bounds import inspect, require
import sys
q = 'ENX.Scan.Flat.Quick.'
needed = 'Compact.sharp Compact.upper Compact.estimate Compact.walk_cost Compact.rows_le superquadratic family long_price grow run charge'.split()
require(inspect(sys.argv[1]), ' '.join(q+n for n in needed) +
    ' ENX.Scan.Flat.Packed.budget ENX.Scan.Flat.Jump.tick_cost ENX.Scan.Flat.idxWidth',
    'Pilot.closure_of_conjecture ENX.Scan.Flat.Quick.exponent ENX.Scan.Flat.Quick.global_bound')
PYTHON
  lake env leanchecker --from-export "$dir/roots.ndjson"
  lake env con-ron --verified --jobs=3 "$dir/roots.ndjson"
  echo "$root replay passed."
done

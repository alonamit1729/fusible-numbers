#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
lake env leanexport Results -- ENX.Ord.fast > "$d/fast.ndjson"
lake env leanexport Results -- ENX.largest_gap_upper > "$d/gap.ndjson"
lake env leanexport Results -- ENX.inverse_gap_lower > "$d/lower.ndjson"
python3 inspect_bounds.py "$d/fast.ndjson" "$d/gap.ndjson" "$d/lower.ndjson"

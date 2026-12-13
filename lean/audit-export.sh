#!/bin/sh
# Supplemental independent inspection of the actual theorem type in
# Lean's interchange format. Requires Python 3 and the pinned Lean release.
set -eu
cd "$(dirname "$0")"
lake build
dir=$(mktemp -d)
trap 'rm -f "$dir/single.ndjson"; rmdir "$dir"' EXIT
lake env leanexport Pilot -- Pilot.conjecture71 > "$dir/single.ndjson"
python3 check_export.py "$dir/single.ndjson"
lake env leanchecker --from-export "$dir/single.ndjson"
lake env con-ron --verified --jobs=3 "$dir/single.ndjson"

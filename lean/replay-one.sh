#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
dir=$(mktemp -d)
trap 'rm -f "$dir/roots.ndjson"; rmdir "$dir"' EXIT
for root in "$@"; do
  echo "Separate single-root export of $root"
  lake env leanexport Results -- "$root" > "$dir/roots.ndjson"
  test -s "$dir/roots.ndjson"
  lake env leanchecker --from-export "$dir/roots.ndjson"
  lake env con-ron --verified --jobs=3 "$dir/roots.ndjson"
  echo "$root replay passed."
done

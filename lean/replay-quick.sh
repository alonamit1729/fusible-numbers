#!/bin/sh
# Requires the 4.36.0 distribution with leanexport and con-ron.
set -eu
cd "$(dirname "$0")"
lake build
dir=$(mktemp -d)
trap 'rm -f "$dir/roots.ndjson"; rmdir "$dir"' EXIT
for root in ENX.Binary.Stein.loop_ok ENX.Binary.Stein.reduce_ok ENX.Scan.Flat.Quick.algorithms ENX.Scan.Flat.Quick.live_width ENX.Scan.Flat.Quick.exponent ENX.Scan.Flat.Quick.separation; do
  echo "Separate single-root export of $root"
  lake env leanexport Results -- "$root" > "$dir/roots.ndjson"
  test -s "$dir/roots.ndjson"
  lake env leanchecker --from-export "$dir/roots.ndjson"
  lake env con-ron --verified --jobs=3 "$dir/roots.ndjson"
  echo "$root replay passed."
done

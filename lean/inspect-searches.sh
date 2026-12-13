#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
lake env leanexport Results -- ENX.Scan.Flat.run > "$dir/run.ndjson"
lake env leanexport Results -- ENX.Search.Run > "$dir/rules.ndjson"
lake env leanexport Results -- ENX.Search.strict_calls > "$dir/bound.ndjson"
python3 inspect_searches.py "$dir/run.ndjson" "$dir/rules.ndjson" "$dir/bound.ndjson"

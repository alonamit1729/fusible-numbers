#!/bin/sh
# Optional numerical tests. These are separate from Lean verification.
set -eu
cd "$(dirname "$0")/../lean"
lake build
python3 -B ../python/FusibleDigits.py
python3 -B ../python/SharedProgram.py --test
for script in crosscheck check_shortest check_packed check_generate check_grid check_peak search-check; do
    echo "Running $script.py"
    python3 -B "../python/$script.py"
done

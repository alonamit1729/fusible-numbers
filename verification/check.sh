#!/bin/sh
set -eu
cd "$(dirname "$0")/../lean"
sh verify.sh
sh replay-combined.sh
sh audit-export.sh
sh replay-compact.sh
sh verify-gap-rule.sh
sh verify-gap-rule-direct.sh
sh verify-gap-rule-corollaries.sh
echo "Combined replay and separate checks of Pilot.conjecture71 and ENX.Scan.Flat.Quick.Compact.sharp passed."

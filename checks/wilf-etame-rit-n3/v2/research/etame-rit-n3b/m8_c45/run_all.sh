#!/usr/bin/env bash
# Coordinator reproduction command for the integrated m8 c=4,5 package.
# Runs all verifiers into a temporary directory and compares with the saved
# logs after normalizing elapsed-time stamps.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p logs
tmp=$(mktemp -d ./.rerun.XXXXXX)
trap 'rm -rf "$tmp"' EXIT
norm() { sed -E 's/ELAPSED [0-9.]+s/ELAPSED Xs/g; s/elapsed [0-9.]+s/elapsed Xs/g; s/in [0-9.]+s/in Xs/g' "$1"; }
python3 verify_c45_exhaustive.py 23 > "$tmp/exhaustive_m23.out"
diff <(norm logs/exhaustive_m23.out) <(norm "$tmp/exhaustive_m23.out")
python3 verify_near_c45.py > "$tmp/near_m22.out"
diff <(norm logs/near_m22.out) <(norm "$tmp/near_m22.out")
python3 verify_lb2_and_targets.py > "$tmp/lb2_targeted.out"
diff <(norm logs/lb2_targeted.out) <(norm "$tmp/lb2_targeted.out")
echo "ALL M8 CHECKS PASSED (integrated)"

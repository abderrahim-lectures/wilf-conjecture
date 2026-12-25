#!/usr/bin/env bash
# Coordinator reproduction command for the integrated m1 corner-bound package.
# Runs all exact verifiers in a temporary directory and compares against the
# saved member outputs modulo elapsed-time lines.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d ./.rerun.XXXXXX)
trap 'rm -rf "$tmp"' EXIT
g++ -O2 -std=c++17 -o "$tmp/corner_ext" corner_ext.cpp
"$tmp/corner_ext" > "$tmp/corner_ext.out"
cmp "$tmp/corner_ext.out" corner_ext.out
python3 sharp_families.py > "$tmp/sharp_families.out"
diff <(grep -v elapsed sharp_families.out) <(grep -v elapsed "$tmp/sharp_families.out")
python3 box_control.py > "$tmp/box_control.out"
diff <(grep -v elapsed box_control.out) <(grep -v elapsed "$tmp/box_control.out")
echo "ALL M1 CORNER-BOUND CHECKS PASSED (integrated)"

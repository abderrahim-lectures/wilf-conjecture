#!/usr/bin/env bash
# Reproduce the exact verification of the cell (q,|L|)=(5,38) (Paper 15 v17).
# Compiles the four C++ tools, regenerates the 13,310,588-row list from the
# committed enumerator, runs the package saved-only verifier, and runs the
# independent D5 aggregation. Takes about two minutes; needs python3 and g++.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
PKG=research/topheavy-beyond-9/D5_q5_L38
SRC=$PKG/scripts
g++ -O2 -std=c++17 -o "$SRC/audit_keys" "$SRC/audit_keys.cpp"
g++ -O2 -std=c++17 -o "$SRC/enum_q5_fast" "$SRC/enum_q5_fast.cpp"
g++ -O2 -std=c++17 -fopenmp -o "$SRC/search_v7" "$SRC/search_v7.cpp"
g++ -O2 -std=c++17 -fopenmp -o "$SRC/unpruned_search" "$SRC/unpruned_search.cpp"
if [ ! -f "$PKG/cells/q5_L38/sigs_q5_L38.txt" ]; then
    "$SRC/enum_q5_fast" 5 38 > "$PKG/cells/q5_L38/sigs_q5_L38.txt"
fi
sha256sum "$PKG/cells/q5_L38/sigs_q5_L38.txt"
(cd "$PKG" && bash run_all.sh --saved-only)
python3 research/topheavy-beyond-10/D8/scripts/aggregate_runs.py

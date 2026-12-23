#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$HERE/bin" "$HERE/certs/raw"

echo "[m5] compiling exact C++ scanners"
g++ -O2 -std=c++17 -o "$HERE/bin/k2df_fast" "$HERE/src/k2df_fast.cpp"
g++ -O2 -std=c++17 -o "$HERE/bin/k3df_theorem_t35" "$HERE/src/k3df_theorem_t35.cpp"
g++ -O2 -std=c++17 -o "$HERE/bin/branches_t35" "$HERE/src/branches_t35.cpp"

echo "[m5] running exact k2df scan t=35"
"$HERE/bin/k2df_fast" 35 > "$HERE/certs/raw/k2df.out"
echo "[m5] running exact k2df scanner cross-check t=34"
"$HERE/bin/k2df_fast" 34 > "$HERE/certs/raw/k2df_t34_check.out"

echo "[m5] running exact k3df (A1>=2) scan t=35"
"$HERE/bin/k3df_theorem_t35" 35 > "$HERE/certs/raw/k3df_a1ge2.out"

echo "[m5] running small-q branch scans t=35: k3dh k4 k4dh k5"
for mode in k3dh k4 k4dh k5; do
  "$HERE/bin/branches_t35" 35 "$mode" > "$HERE/certs/raw/$mode.out"
done

echo "[m5] running exact Python verifier"
python3 "$HERE/verify_all.py"

echo "[m5] ALL DONE"

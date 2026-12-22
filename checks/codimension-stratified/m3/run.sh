#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
g++ -O2 -std=c++17 -o verify_residue verify_residue.cpp
for D in 4 5 6 7; do
  python3 dump_cells.py "$D"
done
for D in 4 5 6 7; do
  ./verify_residue "$D" | tee "residue_D${D}.log"
done
python3 verify_param_box.py | tee param_box.log
python3 verifier.py | tee verifier.log
echo "N3 CODIMENSION PACKAGE: ALL EXACT CHECKS PASSED"

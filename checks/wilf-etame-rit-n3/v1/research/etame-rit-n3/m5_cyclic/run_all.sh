#!/usr/bin/env bash
set -euo pipefail
python3 verify_cyclic.py "$@"

mkdir -p .scratch
g++ -O3 -std=c++17 check_Yd.cpp -o .scratch/check_Yd

# Positive controls: the book X_d itself is residue-injective mod q^2.
for d in 3 5; do
  out=$(.scratch/check_Yd "$d" X)
  echo "$out"
  case "$out" in *"inj=1"*) ;; *) echo "positive control failed for X_$d"; exit 1;; esac
done

# Negative checks: Y_d=X_d U {(1,1,0)} for odd d is wild and non-injective;
# exact exhaustive search over all (a,b,c) mod q^2+1 is integer-only.
for d in $(seq 3 2 29); do
  out=$(.scratch/check_Yd "$d")
  echo "$out"
  case "$out" in *"inj=0"*) ;; *) echo "unexpected injection for Y_$d"; exit 1;; esac
done

echo "RUN_ALL PASSED"

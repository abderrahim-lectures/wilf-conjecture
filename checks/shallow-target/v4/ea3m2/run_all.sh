#!/bin/bash
# Exact reproduction for member m2 (swarm smxyeq3fv): refutation of conj_q4_criterion_C.
# Core checks are instant. Set FULL=1 to also rerun the 235,188,239-row q=4 scan (~3.5 min).
set -euo pipefail
cd "$(dirname "$0")"
python3 verify_counterexample.py
python3 verify_cprime_witnesses.py
if [ "${FULL:-0}" = "1" ]; then
  g++ -O2 -o verify_q4_exhaustive verify_q4_exhaustive.cpp
  : > q4_exhaustive_output.txt
  for m in $(seq 2 17); do ./verify_q4_exhaustive "$m" >> q4_exhaustive_output.txt; done
  grep -q '^m=17 cnt=157746504 violC=0 eqC=1 eqCnontriv=0 violC2=9$' q4_exhaustive_output.txt
  echo "q4 exhaustive scan rerun OK"
fi
echo "ALL M2 CHECKS PASSED"

#!/bin/bash
# Reproduction script for member m3 (swarm smxwhtr8z, direction D8).
# Usage: ./run_all.sh fast   # q=26 certificate + families + soundness tests (~10 s)
#        ./run_all.sh full   # full exhaustion q=26..40 + residue verification (~1 h)
set -e
cd "$(dirname "$0")"
g++ -O2 -o sweep3 sweep3.cpp
g++ -O2 -o residue_verify residue_verify.cpp

if [ "$1" = "full" ]; then
  for q in $(seq 26 40); do
    ./sweep3 $q $((2*q-1)) > fp$q.txt
  done
  ./residue_verify fp26.txt fp27.txt fp28.txt fp29.txt fp30.txt fp31.txt \
    fp32.txt fp33.txt fp34.txt fp35.txt fp36.txt fp37.txt fp38.txt \
    fp39.txt fp40.txt | tee residue_verify_q26_40.out
else
  ./sweep3 26 51 > fp26.txt
fi

python3 q26_certificate.py
python3 verify_families.py
python3 test_soundness.py
python3 test_lemmas.py
echo "ALL CHECKS PASSED"

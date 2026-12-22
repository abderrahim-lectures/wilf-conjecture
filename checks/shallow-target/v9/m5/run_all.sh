#!/bin/bash
# One-command reproduction for member m5 (d7), shallow-target-5.
# Compiles the exact C++ Kunz enumerator and runs the exact verifier.
set -e
cd "$(dirname "$0")"
g++ -O2 -o enum3_bin enum3.cpp
./enum3_bin 12 4 6 - > out_boxA.txt
./enum3_bin 13 4 5 - > out_boxB.txt
python3 verify.py

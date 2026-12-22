#!/usr/bin/env bash
# Single reproduction command for member m5 (swarm smxy17dm3, direction d7).
set -euo pipefail
cd "$(dirname "$0")"
echo "== exact verifier =="
python3 verify_package.py
echo "== level-4 structural lemmas (L1)-(L7), m<=8 =="
python3 verify_level4.py 8
echo "== level-4 classification, m<=9 =="
python3 check_level4_class.py 9 4 | tail -1
echo "== exhaustive m<=8, all residues, levels 1..4 =="
python3 exhaustive_all.py 8 4 | tail -1
echo "== build and run exhaustive level-1 search (m<=45) =="
g++ -O2 -std=c++17 -o walk_exhaust_level1 walk_exhaust_level1.cpp
./walk_exhaust_level1 45 | tail -1
echo "ALL M5 REPRODUCTION STEPS DONE"

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
g++ -O2 -std=c++17 box_scan.cpp -o box_scan
python3 verify_implications.py
./box_scan 2 10 8 > out_2_10_k8.txt 2> err_2_10_k8.txt
./box_scan 11 14 5 > out_11_14_k5.txt 2> err_11_14_k5.txt
./box_scan 15 15 4 > out_15_k4.txt 2> err_15_k4.txt
python3 check_box_outputs.py
echo "ALL M8 EXACT CHECKS PASSED"

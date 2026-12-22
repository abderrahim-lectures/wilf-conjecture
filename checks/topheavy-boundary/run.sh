#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
g++ -O2 -std=c++17 -o exhaustive_wneg_scan exhaustive_wneg_scan.cpp
./exhaustive_wneg_scan | tee exhaustive_scan_out.txt
python3 verify_wneg_constant3.py
sha256sum -c SHA256SUMS

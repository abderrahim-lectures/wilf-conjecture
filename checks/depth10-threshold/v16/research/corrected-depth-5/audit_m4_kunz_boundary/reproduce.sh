#!/usr/bin/env bash
# Single reproduction command for member m4 (swarm smxz9sn7u, direction d6).
# Exact C++ integer exhaustive Kunz scan (q=26..28, m<=7; q=29, m<=6)
# followed by independent exact Python int verifier and SHA-256 manifest.
set -euo pipefail
cd "$(dirname "$0")"
g++ -O3 -std=c++17 -o kunz_scan kunz_scan.cpp
g++ -O3 -std=c++17 -o s12fast s12fast.cpp
./kunz_scan 26 7 > kunz_q26.new
./kunz_scan 27 7 > kunz_q27.new
./kunz_scan 28 7 > kunz_q28.new
./kunz_scan 29 6 > kunz_q29.new
for q in 26 27 28 29; do
  diff -u kunz_q${q}.txt kunz_q${q}.new
  rm -f kunz_q${q}.new
done
sha256sum -c SHA256SUMS
python3 verify_d6.py
echo "D6 REPRODUCTION PASSED"

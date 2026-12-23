#!/bin/sh
# Single reproduction command for m8 / smxz9sn7u direction D package.
set -eu
cd "$(dirname "$0")"
g++ -O2 -std=c++17 -o scripts/finite_support_n4 scripts/finite_support_n4.cpp
timeout 1200 python3 scripts/verify.py
sha256sum -c SHA256SUMS.txt >/dev/null || { echo "SHA256SUMS mismatch"; exit 1; }
echo "SHA256SUMS OK"

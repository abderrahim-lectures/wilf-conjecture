#!/usr/bin/env bash
# Exact checker for Paper 31, the universal genus bound g >= 2m-e-1.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p research/universal-genus-bound/build
g++ -O2 -std=c++17 research/universal-genus-bound/src/row_prune.cpp -o research/universal-genus-bound/src/row_prune
g++ -O2 -std=c++17 research/universal-genus-bound/src/row_verify.cpp -lz -o research/universal-genus-bound/src/row_verify
python3 -I research/universal-genus-bound/audit_exact_only.py
python3 -I verify_v1.py

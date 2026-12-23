#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
if [ ! -x scripts/finite_support_omp ]; then
  g++ -O3 -march=native -std=c++17 -pthread -o scripts/finite_support_omp scripts/finite_support_omp.cpp
fi
python3 scripts/verify_all.py

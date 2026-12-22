#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$ROOT"
g++ -O3 -o research/completion-pq-gapj/enum_residuals research/completion-pq-gapj/enum_residuals.cpp
python3 research/completion-pq-gapj/verify_sparse_audit.py
./research/completion-pq-gapj/enum_residuals
python3 research/completion-pq-gapj/verify_duplication_audit.py

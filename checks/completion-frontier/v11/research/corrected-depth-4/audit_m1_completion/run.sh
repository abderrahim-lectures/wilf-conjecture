#!/usr/bin/env bash
# Single reproduction command for the completion-layer certificate package.
# Fast check (~20 s): re-runs every scan, checks residual lists, coverage,
# statuses and re-solves a deterministic sample with cadical.
# Add --full to re-solve all 77,983 CNF tasks from scratch (~65 min on 4 cores).
set -euo pipefail
cd "$(dirname "$0")"
python3 code/verify_all.py "$@"

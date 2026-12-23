#!/usr/bin/env bash
# Exact depth-28 v3 verification: structural coverage check and the full exact
# verifier (all 4,946 records, margin coverage, boundary records).
set -euo pipefail
cd "$(dirname "$0")"
if [ ! -f certs/q28_residual_v3.jsonl ]; then gunzip -k certs/q28_residual_v3.jsonl.gz; fi
python3 check_v3_coverage.py
VERIFY_PROCS="${VERIFY_PROCS:-12}" python3 verify_depth28_v3.py

#!/usr/bin/env bash
# Single reproduction command for direction d3 (member m4, swarm smy1jmwjb).
# Exact integer arithmetic only; no floating point.
set -euo pipefail
cd "$(dirname "$0")"
python3 verify_m4.py | tee verify_m4_run.out
echo "--- sha256 ---"
sha256sum stg_core.py verify_m4.py verify_m4_certificate.json verify_m4_run.out

#!/usr/bin/env bash
# Single reproduction command for direction D8 (independent soundness audit).
# Runs every audit script in sequence, saving exact logs under logs/.
# Total runtime ~7-8 min on the shared VM (exact enumeration + controls).
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$HERE"
mkdir -p logs build
python3 -u scripts/audit_q4_L30.py     2>&1 | tee logs/audit_q4_L30.out
python3 -u scripts/audit_d1_result.py  2>&1 | tee logs/audit_d1_result.out
python3 -u scripts/audit_k9.py         2>&1 | tee logs/audit_k9.out
python3 -u scripts/audit_prunings.py   2>&1 | tee logs/audit_prunings.out
python3 -u scripts/audit_m2_all_certs.py 2>&1 | tee logs/audit_m2_all_certs.out
python3 -u scripts/audit_D4_result.py 2>&1 | tee logs/audit_D4_result.out
echo "D8_ALL_AUDITS_PASSED"

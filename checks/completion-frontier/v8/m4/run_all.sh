#!/usr/bin/env bash
# Single-command reproduction for member m4 (swarm smxy17dm3, direction d10).
# Recomputes all exact layer scans, verifies all saved solver records,
# reruns a deterministic cadical sample, and rewrites the certificate.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
mkdir -p .scratch logs certs results
python3 code/scan_layers.py > logs/scan_all.out 2>&1
python3 code/verify_all.py --sample "${SAMPLE:-5}" > logs/verify_all.out 2>&1
python3 code/make_certificate.py > logs/make_certificate.out 2>&1
sha256sum certs/scan_summary.json certs/residuals_all.jsonl certs/kunz_records.jsonl \
  results/certificate.json results/proposed_nodes.json REPORT.md run_all.sh \
  code/lib_indep.py code/kunz_indep.py code/scan_layers.py code/solve_layers.py \
  code/verify_all.py code/make_certificate.py logs/scan_all.out logs/verify_all.out > logs/SHA256SUMS.txt
tail -12 logs/verify_all.out
cat logs/make_certificate.out
echo "ALL m4 CHECKS PASSED"
# For a full independent cadical re-run of all 117,459 UNSAT tasks (~2-3h CPU):
#   python3 code/verify_all.py --rerun-all --sample 0

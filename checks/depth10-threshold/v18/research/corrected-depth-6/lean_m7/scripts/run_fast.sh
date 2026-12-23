#!/usr/bin/env bash
# Fast reproduction using prebuilt native Lean binaries (no compilation).
set -euo pipefail
HERE="$(cd "$(dirname "$0")/.." && pwd)"
cd "$HERE"
CERT="../../../research/corrected-depth-5/depth27_full/certs"
CAP="../../../research/corrected-depth-4/audit_m6_chain_margin/out/cap_table_ext_17_200.jsonl"
D28="../../../research/corrected-depth-6/depth28"
sha256sum -c results/input_sha256.txt
./lean/certcheck 27 "$CERT/q27_residual.jsonl" | tee results/certcheck_q27_residual.log
./lean/certcheck 27 "$CERT/q27_boundary_fast.jsonl" | tee results/certcheck_q27_boundary.log
./lean/pkgcheck 27 "$CAP" "$CERT/q27_residual.jsonl" "$CERT/q27_boundary_fast.jsonl" | tee results/pkgcheck_q27.log
./lean/pkgcheck q28-margin "$D28/q28_margin_summary.json" "$D28/q28_residual_after_margin.jsonl" 28 | tee results/pkgcheck_q28_margin.log
./lean/certcheck 28 "$D28/certs/q28_residual.jsonl" | tee results/certcheck_q28_residual.log
./lean/certcheck 28 "$D28/certs/q28_boundary_fast.jsonl" | tee results/certcheck_q28_boundary.log
PYTHONDONTWRITEBYTECODE=1 python3 scripts/check_q28_partial_coverage.py | tee results/q28_partial_coverage.log
echo "ALL LEAN EXACT VERIFICATION RUNS AND Q28 COVERAGE CHECK PASSED"

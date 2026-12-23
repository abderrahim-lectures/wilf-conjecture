#!/usr/bin/env bash
# Exact verification layer for corrected-depth-7 (native Lean 4 + exact Python).
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
mkdir -p results

echo "=== [1/6] SHA-256 manifest ==="
for gz in ../depth28_closure/certs/q28_residual_v3.jsonl.gz ../../corrected-depth-6/depth28/certs/q28_residual_v2.jsonl.gz; do
  raw="${gz%.gz}"
  if [ ! -f "$raw" ]; then gunzip -k "$gz"; fi
done
sha256sum -c SHA256SUMS

# Build the two native Lean 4 checkers from the published sources when absent.
LEAN_BIN="$(command -v lean || true)"; [ -n "$LEAN_BIN" ] || LEAN_BIN="$HOME/.elan/bin/lean"
LEANC_BIN="$(command -v leanc || true)"; [ -n "$LEANC_BIN" ] || LEANC_BIN="$HOME/.elan/bin/leanc"
if [ ! -x lean/certcheck ]; then
  "$LEAN_BIN" -c lean/CertCheck.c lean/CertCheck.lean
  "$LEANC_BIN" -O2 lean/CertCheck.c -o lean/certcheck
fi
if [ ! -x lean/pkgcheck ]; then
  "$LEAN_BIN" -c lean/PackageCheck.c lean/PackageCheck.lean
  "$LEANC_BIN" -O2 lean/PackageCheck.c -o lean/pkgcheck
fi

echo "=== [2/6] Native Lean CertCheck on q28 v3 residual (4,946 records) ==="
./lean/certcheck 28 data/q28_residual_v3.jsonl | tee results/lean_certcheck_q28_v3.log
grep -Fx 'records=4946 free=2646 cell=2300 distinct_profiles=2651 bad=0' results/lean_certcheck_q28_v3.log
grep -Fx 'minLB_num=52110783413 minLB_den=10000000000' results/lean_certcheck_q28_v3.log

echo "=== [3/6] Exact Python coverage of q28 v3 ==="
python3 scripts/verify_v3_coverage.py | tee results/verify_v3_coverage.log
grep -Fx 'V3 COVERAGE PASSED: profiles=2651 records=4946 free_profiles=2646 cell_profiles=5 cell_keys=460' results/verify_v3_coverage.log

echo "=== [4/6] Native Lean q28 margin reduction ==="
./lean/pkgcheck q28-margin data/q28_margin_summary.json data/q28_residual_after_margin.jsonl 28 | tee results/lean_pkgcheck_q28_margin.log
grep -Fx 'q28_total=4984 expected_kept=2651 expected_kept_cells=2651 kept_records=2651 bad=0' results/lean_pkgcheck_q28_margin.log
grep -Fx 'LEAN Q28 MARGIN REDUCTION CHECK PASSED' results/lean_pkgcheck_q28_margin.log

echo "=== [5/6] Native Lean q28 boundary records + coarse containment ==="
./lean/certcheck 28 data/q28_boundary_fast.jsonl | tee results/lean_certcheck_q28_boundary.log
grep -Fx 'records=212 free=0 cell=212 distinct_profiles=53 bad=0' results/lean_certcheck_q28_boundary.log
./lean/pkgcheck q28-boundary 28 data/q28_boundary_fast.jsonl | tee results/lean_pkgcheck_q28_boundary.log
grep -Fx 'q28_boundary_records=212 boundary_profiles=53 expected_profiles=53 boundary_bad=0 parse_bad=0' results/lean_pkgcheck_q28_boundary.log
grep -Fx 'q28_coarse_fine_cells=460 q28_coarse_ok=true' results/lean_pkgcheck_q28_boundary.log
python3 scripts/verify_boundary_minlb.py | tee results/verify_boundary_minlb.log
grep -F 'BOUNDARY MIN-LB PASSED: records=212 profiles=53' results/verify_boundary_minlb.log

echo "=== [6/6] Native Lean q28 v2 partial-coverage regression ==="
./lean/certcheck v2coverage 28 data/q28_residual_v2.jsonl data/q28_open_residual_v2.json data/q28_residual_after_margin.jsonl | tee results/lean_v2coverage.log
grep -Fx 'v2_records=4092 free_records=2252 cell_records=1840 certified_free_profiles=2252 certified_cell_profiles=4 certified_profiles=2256 open=395 open_n10=75 open_n14=320 kept=2651' results/lean_v2coverage.log
grep -Fx 'exp_cells=460 bad=0 cov_bad=0 open_bad=0 kept_bad=0 union_bad=0' results/lean_v2coverage.log
grep -Fx 'LEAN V2 COVERAGE CHECK PASSED' results/lean_v2coverage.log

echo "ALL CORRECTED-DEPTH-VII LEAN VERIFICATION CHECKS PASSED"

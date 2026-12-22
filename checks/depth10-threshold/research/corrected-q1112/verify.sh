#!/usr/bin/env bash
# Single-command exact reproduction/verification for results/corrected-q1112.md.
set -euo pipefail
cd "$(dirname "$0")/../.."
PROCS="${PROCS:-2}"
P=research/corrected-q1112
echo "== arithmetic tables and profile counts =="
python3 "$P/exact_checks.py"
echo "== independent audit of analytic truncation-defect proof + m3 boundary certs =="
python3 "$P/audit_m3_analytic.py"
echo "== member m3 own verifier =="
python3 .ultramath/smxwy35aq/m3/check_boundary.py
echo "== independent cell-free certificates: q=11 n=7..11 =="
python3 "$P/verify_certs.py" 11 7 11 \
  "$P/certs/q11_n7.jsonl.gz" "$P/certs/q11_n8.jsonl.gz" \
  "$P/certs/q11_n9.jsonl.gz" "$P/certs/q11_n10.jsonl.gz" \
  "$P/certs/q11_n11.jsonl.gz" --procs "$PROCS"
echo "== independent cell-free certificates: q=12 n=7,8 =="
python3 "$P/verify_certs.py" 12 7 8 \
  "$P/certs/q12_n7.jsonl.gz" "$P/certs/q12_n8.jsonl.gz" --procs "$PROCS"
echo "== independent q=12 support-{1,2} boundary certificates (n=11,12) =="
python3 "$P/verify_boundary_support12.py"
echo "== extended sparse range |L| <= 2q+12 (independent boundary check) =="
python3 "$P/verify_completion_2q12.py"
echo "== support-{1,2} W_0<0 refutation =="
python3 "$P/verify_support12_refutation.py"
echo "== member m5 completion verifier (|L|<=2q+25 and small-depth frontier) =="
python3 .ultramath/smxwy35aq/m5/.ultramath/smxwy35aq/m5/verify_completion_q26.py
echo "== member m4 Task 4 verifier =="
(cd .ultramath/smxwy35aq/m4 && python3 verify_task4.py)
echo "== member m6 top-layer all-q verifier =="
(cd .ultramath/smxwy35aq/m6 && python3 scripts/verify_top_layer_allq.py)
echo "== top-layer analytic theorem q=10,11,12 =="
python3 research/corrected-general-q10/top_layer/verify_top_layer_Bq.py
echo "== baseline q=11,12 n=3..6 exact certificates =="
for q in 11 12; do
  for n in 3 4 5 6; do
    python3 research/corrected-general-q10/m6_ext/scripts/verify_gen_certs.py "$q" "$n" "$n" \
      "research/corrected-general-q10/m6_ext/out/base_q${q}_n${n}.jsonl.gz"
  done
done
echo "== support-{1,2} base/floor-window profile certificates =="
python3 "$P/verify_support12_profiles.py"
python3 "$P/audit_support12_apery.py"
echo "ALL CORRECTED-Q1112 VERIFICATIONS PASSED"

#!/usr/bin/env bash
# Single-command reproduction of the exact checks for results/corrected-general-q10.md
# Run from the repository root:   bash research/corrected-general-q10/verify.sh
# Optional: PROCS=4 (parallel workers, default 2); FAST=1 skips the long base-cert sweeps.
set -euo pipefail
cd "$(dirname "$0")/../.."
HERE=research/corrected-general-q10
PROCS=${PROCS:-2}

echo "== 1. integration number checks (B_10 table, criterion, witnesses, propagation table)"
python3 $HERE/integration/verify_numbers.py

echo "== 2. analytic top-layer theorem for q=10,11,12 (p_{q-1}>0 => W_0>=B_q(n))"
python3 $HERE/top_layer/verify_top_layer_Bq.py

echo "== 3. independent exact verification of the cell-free p_9>0, n=10 certificates"
python3 $HERE/p9_direct/verify_free_p9.py $HERE/p9_direct/certs/free_p9_n10.jsonl.gz 10

if [ "${FAST:-0}" != "1" ]; then
  echo "== 4. exact audit of the q=10 base (p_9=0) certificates (independent checker)"
  for f in base_n3_4 base_n5_6 base_n7 base_n8 base_n9_p0 base_n9_p1 base_n10_p0 base_n10_p1 base_n10_p2 base_n10_p3; do
    f="$HERE/base/certs/$f.jsonl.gz"
    [ -f "$f" ] || { echo "missing $f" >&2; exit 1; }
  done
  M=$HERE/integration/margins
  mkdir -p $M
  python3 $HERE/integration/audit_q10.py $HERE/base/certs/base_n3_4.jsonl.gz  --procs $PROCS --nlo 3 --nhi 4 --margins-out $M/n3_4.json
  python3 $HERE/integration/audit_q10.py $HERE/base/certs/base_n5_6.jsonl.gz  --procs $PROCS --nlo 5 --nhi 6 --margins-out $M/n5_6.json
  python3 $HERE/integration/audit_q10.py $HERE/base/certs/base_n7.jsonl.gz    --procs $PROCS --nlo 7 --nhi 7 --margins-out $M/n7.json
  python3 $HERE/integration/audit_q10.py $HERE/base/certs/base_n8.jsonl.gz    --procs $PROCS --nlo 8 --nhi 8 --margins-out $M/n8.json
  # n=9 certificates are stored as two complementary parts p0/p1 (partition of the profile list)
  python3 $HERE/integration/audit_q10.py $HERE/base/certs/base_n9_p0.jsonl.gz --procs $PROCS --nlo 9 --nhi 9 --part 0/2 --margins-out $M/n9_p0.json
  python3 $HERE/integration/audit_q10.py $HERE/base/certs/base_n9_p1.jsonl.gz --procs $PROCS --nlo 9 --nhi 9 --part 1/2 --margins-out $M/n9_p1.json
  # 4-part split of the n=10 profile list; the concentrated profile is skipped
  for i in 0 1 2 3; do
    python3 $HERE/integration/audit_q10.py $HERE/base/certs/base_n10_p$i.jsonl.gz --procs $PROCS --nlo 10 --nhi 10 --part $i/4 --margins-out $M/n10_p$i.json
  done
  python3 $HERE/integration/aggregate_margins.py $M/*.json
fi

echo "== 5. accepted member packages (sharpness, rho-minimality, completion, realizability)"
(cd $HERE/sharpness && bash verify.sh >/dev/null && echo "sharpness verify OK")
(cd $HERE/completion && bash verify.sh >/dev/null && echo "completion verify OK")
(cd $HERE/realizability && bash verify.sh >/dev/null && echo "realizability verify OK")
(cd $HERE/rho && bash run.sh >/dev/null && echo "rho-minimality verify OK")

echo "== 6. Lean 4 formal checks (dual soundness, B_10 arithmetic, band envelope, sample certs)"
bash $HERE/lean/verify.sh >/dev/null && echo "lean verify OK"

echo "ALL CORRECTED-GENERAL-Q10 CHECKS PASSED"

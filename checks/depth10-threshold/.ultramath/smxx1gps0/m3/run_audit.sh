#!/usr/bin/env bash
# Single-command exact reproduction of the m3 (d4) audit package.
set -euo pipefail
cd "$(dirname "$0")"

echo "== 1. core Task-4 audit (prior m4 certs, identities, m<=6 enum) =="
python3 verify_task4_audit.py

echo "== 2. exact primal-dual optimality of all 3078 type-window LPs =="
python3 audit_exact_lp.py

echo "== 3. single-level exact-profile-minimum family =="
python3 verify_family.py

echo "== 4. cell-wise Farey refinement certificates =="
python3 verify_cellwise_n3.py

echo "== 5. independent audit of m6/m7/m1 witnesses =="
python3 audit_others.py

echo "== 5b. independent audit of d2 Family B_k and d8 n=2 families =="
python3 audit_d2_d8.py

echo "== 6. independent Kunz enumeration m<=8 (and optional m<=10) =="
g++ -O3 -std=c++17 enum_indep.cpp -o enum_indep
./enum_indep 8 10 12 > enum_m8_check.txt
echo "m<=8 independent enumeration written to enum_m8_check.txt"
if [ "${RUN_M10:-0}" = "1" ]; then
  ./enum_indep 10 10 12 > enum_m10_check.txt
  diff <(tail -n +2 enum_m10_check.txt) <(tail -n +2 enum_m10.txt)
  echo "m<=10 independent enumeration matches saved enum_m10.txt (rows)"
fi
echo "ALL AUDIT VERIFIERS PASSED"

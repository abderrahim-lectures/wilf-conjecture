#!/usr/bin/env bash
# Reproduction script for member m7 (swarm smxwhtr8z, direction d7):
# formal-verification and axiom-path audit of the top-heavy p_q criterion.
#
# Run from this directory:  bash run_audit.sh
# Everything is exact-integer; Lean 4 + Mathlib is used for Criterion.lean.
set -euo pipefail
cd "$(dirname "$0")"

echo "== 1. exact Python audit: identities, truncation, criterion box =="
python3 verify_foundations.py
python3 verify_foundations.py --big

echo "== 2. independent signature counts (q=4, rho=0): 55,951 / 453,874 =="
python3 audit_signatures_q4.py

echo "== 3. Lean 4: exact p_q-interval criterion (standard axioms only) =="
lean Criterion.lean -o Criterion.olean
LEAN_PATH="$LEAN_PATH:." lean CriterionAxioms.lean

echo "== 4. independent Kunz brute force vs batch_q4 signature search =="
g++ -O2 -std=c++17 indep_kunz_check.cpp -o indep_kunz_check
# all (m,a1..a4,d2,d3,d4) tuples with m <= 9 and a sum = m-1
python3 - <<'EOF'
lines=[]
for m in range(4,10):
    for a1 in range(0,m):
        for a2 in range(0,m-a1):
            for a3 in range(0,m-a1-a2):
                a4=m-1-a1-a2-a3
                for d2 in range(0,a2+1):
                    for d3 in range(0,a3+1):
                        for d4 in range(0,a4+1):
                            lines.append(f"{m} {a1} {a2} {a3} {a4} {d2} {d3} {d4}")
open('all_tuples_m9.txt','w').write("\n".join(lines)+"\n")
print("tuples written:",len(lines))
EOF
if [ -x ../../smxwagqtv/m6/batch_q4 ]; then
  ../../smxwagqtv/m6/batch_q4 --max=1000000000 all_tuples_m9.txt > batch_all9.out
  head -1 batch_all9.out
  ./indep_kunz_check 9 --dump --all | grep -E '^[0-9]' | sort -n > realized_m9_all.txt
  python3 - <<'EOF'
found=set()
for line in open('batch_all9.out'):
    if line.startswith('FOUND'):
        _,m,a1,a2,a3,a4,d2,d3,d4 = line.split()
        found.add(tuple(map(int,(m,a1,a2,a3,a4,d2,d3,d4))))
real=set(tuple(map(int,l.split())) for l in open('realized_m9_all.txt'))
print("batch_q4 found:",len(found)," independent realizable:",len(real),
      " symmetric difference:",len(found^real))
assert found==real
print("batch_q4 search logic agrees with independent brute force for m<=9")
EOF
else
  echo "(batch_q4 not present; skipping cross-check)"
fi

if [ -x ../../smxwagqtv/m6/conc_n3 ]; then
  echo "== 4b. re-run of m6 concentrated n=3 enumeration (m<=100) =="
  ../../smxwagqtv/m6/conc_n3 100 | head -1 | tee conc_n3_m100_rerun.out
fi

echo "== 5. axiom-path check/build (shared file; run by coordinator) =="
if [ -f ../../../axiom-path/axiom-path.json ]; then
  python3 ../../../tools/scripts/axiom-path.py check ../../../axiom-path || true
fi
echo "ALL AUDIT STEPS COMPLETED"

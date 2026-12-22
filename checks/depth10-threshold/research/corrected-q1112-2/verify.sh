#!/usr/bin/env bash
# Single-command exact verification for results/corrected-q1112-2.md.
# Runs every accepted/audited verifier of swarm smxxp7k8a (m3, m7 Lean, m1, m4,
# m2, m6 coordinator audit, m8 sample scans).  Exact integer/Fraction/Lean only.
set -euo pipefail
cd "$(dirname "$0")/../.."
ROOT="$(pwd)"
echo "== m3 (d8): strict profile gap for all q>=7, tie classification =="
( cd .ultramath/smxxp7k8a/m3 && python3 verify_all.py )
echo "== m7 (d5): Lean 4 semigroup-to-band-table passage =="
bash .ultramath/smxxp7k8a/m7/verify.sh
echo "== m1 (d6, coordinator-audited): perfect-basis obstruction =="
( cd .ultramath/smxxp7k8a/m1 && python3 verify.py )
echo "== m4 (d4): extended Farey H(q,n) table and collision example =="
( cd .ultramath/smxxp7k8a/m4 && python3 verify.py )
echo "== m2 (d2): exact fixed-(q,n) minima at q=6,n=3 (CAD + LP + finite) =="
( cd .ultramath/smxxp7k8a/m2 && bash run_all.sh )
echo "== m6 (d3, coordinator-audited): cap certificates and q=17 closure =="
python3 research/corrected-q1112-2/audit_m6_q17.py
echo "== m8 (d7): sparse completion layers q=10..18 (scan + sample tasks; full logs in m8/) =="
( cd .ultramath/smxxp7k8a/m8 && python3 verify_all.py --sample 100 --procs 2 certs_layer3 )
( cd .ultramath/smxxp7k8a/m8 && python3 verify_all.py --sample 50 --procs 2 certs_layer2 )
echo "== m5 (d1): small-depth completion layers q=5..9 and q=4,|L|=21 reduction =="
( cd .ultramath/smxxp7k8a/m5 && python3 verify.py --recheck 2 )
( cd .ultramath/smxxp7k8a/m5 && python3 q4_L21_analysis.py | head -6 )
echo "ALL CORRECTED-Q1112-2 VERIFICATIONS PASSED"

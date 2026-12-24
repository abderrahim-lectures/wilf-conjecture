#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
echo "== 1. ns_ref self-test"; python3 ns_ref.py | tail -1
echo "== 2. all semigroups genus <= 18: identities + W>=0"; python3 genus_tree.py 18 2>/dev/null | tail -3
echo "== 3. Prop 3.4 delta inequalities genus <= 15"; python3 verify_delta_ineq.py 15 | tail -1
echo "== 4. invariant scan genus <= 18"; python3 invariant_scan.py 18 | head -4
echo "== 5. canonical divset models genus <= 18"; python3 divset_model_check.py 18 | tail -2
echo "== 6. semimodule audit (AMF Conj 4.9 / Table 2)"; python3 semimodule_audit.py 2>/dev/null | tail -5
echo "== 7. independent audit of m3 semimodules"; python3 audit_m3.py | grep -E "genus<=18|semimodule enum" 
echo "== 8. independent audit of m5 Kunz polyhedron"; python3 audit_m5.py | tail -9
echo "== 9. independent audit of m6 carry sumsets"; python3 audit_m6.py | tail -10
echo "== 10. independent audit of m7 tree transforms"; python3 audit_m7.py | tail -8
echo "== 11. synthesis: graded divset vs LP/Hilbert family"; python3 synthesis_divset_vs_lp.py | tail -6
echo "== ALL AUDIT CHECKS PASSED"

#!/usr/bin/env bash
# Reproduction script for .ultramath/smxwy35aq/m8 (d6, m8).
# All arithmetic is exact: Lean 4 kernel/native_decide or Python Fractions.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=".:${LEAN_PATH:-}"

echo "== DualCertificate + DualCertificateString (copied from research/corrected-general-q10/lean) =="
lean -o DualCertificate.olean DualCertificate.lean
lean -o DualCertificateString.olean DualCertificateString.lean

echo "== Q1112Arithmetic =="
lean -o Q1112Arithmetic.olean Q1112Arithmetic.lean

echo "== Q1112Assembly =="
lean -o Q1112Assembly.olean Q1112Assembly.lean

echo "== TopLayerMin =="
lean -o TopLayerMin.olean TopLayerMin.lean

echo "== Defect (Catalan boundary identity) =="
lean -o Defect.olean Defect.lean

echo "== regenerate and kernel-check the eight q=11/12 min-margin certificates =="
python3 gen_q1112_certs_lean.py
lean -o Q1112Certs.olean Q1112Certs.lean

echo "== axiom audit =="
lean CheckAxioms.lean | tee out/axioms.out

echo "== exact Python cross-checks of the eight extracted records (fast) =="
python3 - <<'PY'
import json, sys
from fractions import Fraction as F
sys.path.insert(0, '.')
import model_indep as M
summary = json.load(open('out/lean_cert_summary.json'))
assert len(summary) == 8
for r in summary:
    q = r['q']; n = r['n']; p = r['p']
    assert sum(p) == n and len(p) == q - 1 and p[-1] == 0 and p[0] >= 1
    lb = F(*r['lb']); lbB = F(*r['lbB'])
    assert lbB == lb + M.Phi(q, n) - M.Bfun(q, n)
    assert lbB > F(-1)
    print(f"q={q} n={n} p={p} cell={r['lam']},{r['mu']} open={r['op']} "
          f"N={r['N']} M={r['M']} ysup={r['ysup']} lbB={lbB} (exact, > -1)")
print("FAST EXACT CHECKS PASSED")
PY

echo "LEAN 4 FORMAL VERIFICATION PASSED"

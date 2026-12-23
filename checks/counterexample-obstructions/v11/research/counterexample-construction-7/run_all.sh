#!/usr/bin/env bash
# Umbrella reproduction command for results/counterexample-construction-7.md.
# Exact integer / Fraction / exact C++ / exact CNF SAT / LRAT / Lean checks only.
# Run from repository root.  Wall time depends strongly on shared VM load.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
BASE=research/counterexample-construction-7

echo "== t=36 coordinator dispatch verifier =="
python3 "$BASE/scripts/verify_t36_dispatch.py"

echo "== t=36 swarm packages: m5, m7, m3 =="
( cd .ultramath/smxzjopzd/m5 && bash run_all.sh >/dev/null && echo "m5 t=36 scans OK" )
( cd .ultramath/smxzjopzd/m7 && bash run_all.sh >/dev/null && echo "m7 t=36 closure OK" )
( cd .ultramath/smxzjopzd/m3 && python3 verify_t36_audit.py >/dev/null && sha256sum -c SHA256SUMS >/dev/null && echo "m3 T36Audit OK" )

echo "== m4 foundational soundness package =="
( cd .ultramath/smxzjopzd/m4 && bash run_all.sh >/dev/null && echo "m4 foundational audit OK" )

echo "== m8 symmetry package =="
( cd .ultramath/smxzjopzd/m8 && bash run_all.sh >/dev/null && echo "m8 symmetry OK" )

echo "== m2 frontier ledger =="
( cd .ultramath/smxzjopzd/m2 && bash run_all.sh >/dev/null && echo "m2 ledger OK" )

echo "== rebuild canonical Delta=43/44 certificates and verify =="
python3 "$BASE/scripts/build_full.py" all
python3 "$BASE/scripts/verify_delta.py" 43
python3 "$BASE/scripts/verify_delta.py" 44

echo "== m1 proof layer / reflection erratum =="
if [ -f .ultramath/smxzjopzd/m1/run_all.sh ]; then
  ( cd .ultramath/smxzjopzd/m1 && bash run_all.sh >/dev/null && echo "m1 proof layer OK" )
else
  ( cd .ultramath/smxzjopzd/m1 && python3 scripts/check_reflection_bug.py >/dev/null && python3 scripts/test_units.py >/dev/null && echo "m1 reflection/unit checks OK" )
fi

echo "== axiom path check/build =="
python3 tools/scripts/axiom-path.py check
python3 tools/scripts/axiom-path.py build >/dev/null

echo "== SHA manifests =="
( cd "$BASE" && sha256sum -c SHA256SUMS >/dev/null && echo "CC7 SHA OK" )
echo "ALL COUNTEREXAMPLE-CONSTRUCTION-7 CHECKS PASSED"

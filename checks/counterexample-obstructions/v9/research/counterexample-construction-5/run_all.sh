#!/usr/bin/env bash
# Umbrella reproduction command for results/counterexample-construction-5.md.
# Exact integer / Fraction / CNF / Lean checks only.  Run from repository root.
# Estimated wall time ~25-40 min depending on shared-VM load.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$ROOT"

echo "== axiom path check =="
python3 tools/scripts/axiom-path.py check
python3 tools/scripts/axiom-path.py build >/dev/null

echo "== m8 sparse t=27,28,29 (dual additive closure) =="
python3 .ultramath/smxym6ggh/m8/verify_t27.py | tail -1
python3 .ultramath/smxym6ggh/m8/verify_t28_t29.py | tail -1
python3 .ultramath/smxym6ggh/m8/audit_kunz_sat.py | tail -1
( cd .ultramath/smxym6ggh/m8 && sha256sum -c SHA256SUMS >/dev/null && echo "m8 SHA256SUMS OK" )

echo "== m4 LRAT certificate layer =="
bash .ultramath/smxym6ggh/m4/run_all.sh | tail -1

echo "== m1 q=9 level-closure filter =="
( cd .ultramath/smxym6ggh/m1 && python3 scripts/verify_closure_delta41.py | tail -1 )
echo "   (optional full all-record re-solve: cd .ultramath/smxym6ggh/m1 && python3 scripts/verify_closure_delta41.py --full)"

echo "== m5 adversarial constructions and settlement =="
python3 .ultramath/smxym6ggh/m5/scripts/verify_m5.py | tail -1

echo "== m6 audit and Lean formalization =="
bash .ultramath/smxym6ggh/m6/run_all.sh | tail -1

echo "== m3 uniform analytic and layers t=30..34 =="
( cd .ultramath/smxym6ggh/m3 && python3 verify_large_q_uniform.py | tail -1 \
  && python3 verify_cycle_lemma.py | tail -1 \
  && python3 verify_barriers.py | tail -1 \
  && python3 k2dh_scan.py 27 28 29 30 31 32 33 34 | tail -1 )
( cd .ultramath/smxym6ggh/m3 && python3 verify_t30.py | tail -1 )
python3 research/counterexample-construction-5/verification/coordinator_verify_m3_sample.py | tail -1
( cd .ultramath/smxym6ggh/m3 && sha256sum -c SHA256SUMS >/dev/null && echo "m3 SHA256SUMS OK" )
echo "   (optional full layer verifiers t31..t34: cd .ultramath/smxym6ggh/m3 && python3 verify_t31.py --fast && python3 verify_t32.py --fast && python3 verify_t33.py --fast && python3 verify_t34.py --fast)"

echo "== m7 independent DP/transient proof t=27..30 =="
( cd .ultramath/smxym6ggh/m7 && python3 verify.py --skip-scan-rerun --skip-classify-rerun --skip-smallq-rerun | tail -1 \
  && sha256sum -c SHA256SUMS >/dev/null && echo "m7 SHA256SUMS OK" )

echo "== m2 q=9 p_q=1 Delta=41,42 (first open Delta=43) =="
( cd .ultramath/smxym6ggh/m2 && bash run_all.sh | grep -E 'ALL DELTA=.*PASSED' \
  && sha256sum -c SHA256SUMS >/dev/null && echo "m2 SHA256SUMS OK" )

echo "ALL COUNTEREXAMPLE-CONSTRUCTION-5 CHECKS PASSED"

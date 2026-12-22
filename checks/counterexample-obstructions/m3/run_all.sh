#!/usr/bin/env bash
# Single reproduction command for member m3 (swarm smxy17dm3, direction d4).
# Compiles the Lean 4 formalizations, prints the axiom audits, and runs the
# exact integer cross-checks.  No floating point is used in any assertion.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
REPO="$(cd "$HERE/../../.." && pwd)"
export LEAN_PATH="$HERE:$REPO/lean/.lake/build/lib/lean:${LEAN_PATH:-}"
cd "$HERE"

echo "== compile Conj4.lean =="
lean -o Conj4.olean Conj4.lean

echo "== compile PQ1PairCount.lean =="
lean -o PQ1PairCount.olean PQ1PairCount.lean

echo "== axiom audit: Conj4 =="
lean CheckConj4.lean | tee axioms_conj4.out

echo "== axiom audit: PQ1PairCount =="
lean CheckPQ1.lean | tee axioms_pq1_paircount.out

echo "== exact Kunz cross-check: Conj4 inequality and equality (e >= 4) =="
python3 verify_conj4_kunz_check.py | tee verify_conj4_kunz_check.out

echo "== exact Kunz cross-check: level carry and level-9 pair count =="
python3 verify_level_carry.py | tee verify_level_carry.out

echo "ALL M3 d4 CHECKS COMPLETED"

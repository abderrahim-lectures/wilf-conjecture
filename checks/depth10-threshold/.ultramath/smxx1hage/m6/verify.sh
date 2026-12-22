#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
REPO="$(cd "$ROOT/../../.." && pwd)"
export LEAN_PATH="$ROOT/lean:$REPO/lean/.lake/build/lib/lean:${LEAN_PATH:-}"
cd "$ROOT"

echo "== Python exact verification =="
python3 scripts/verify_python.py

echo "== Lean 4 kernel/native_decide compilation =="
cd "$ROOT/lean"
for f in FiniteCert CertSound Support12Certs SparseChecks FamilyAlgebra Q7Structure Q7Witness CheckAxioms; do
  echo "-- compiling $f.lean"
  lake_env_lean="lean"
  timeout 900 "$lake_env_lean" -o "$f.olean" "$f.lean"
done
echo "== Axiom audit =="
LEAN_PATH="$LEAN_PATH" lean CheckAxioms.lean
echo "ALL M6 CHECKS PASSED"

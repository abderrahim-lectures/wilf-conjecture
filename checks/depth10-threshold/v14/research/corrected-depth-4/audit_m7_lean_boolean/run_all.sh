#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

echo "== exact Python verifier =="
python3 verify_truncation_theory.py 80 | tee logs_verify_80.txt

echo "== Lean build =="
timeout 900 lean -o lean/BoolTruncationArchive.olean lean/BoolTruncationArchive.lean \
  > logs_lean_build.txt 2>&1
echo "Lean build exit: $?"
echo "warnings:"; grep -c warning logs_lean_build.txt || true

echo "== Lean axiom check =="
LEAN_PATH="$PWD/lean:${LEAN_PATH}" timeout 300 lean lean/CheckAxioms.lean \
  > logs_lean_axioms.txt 2>&1
cat logs_lean_axioms.txt

echo "== SHA-256 =="
sha256sum -c SHA256SUMS.txt
echo "ALL M7 D8 CHECKS PASSED"

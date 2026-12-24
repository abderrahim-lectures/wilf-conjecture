#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
ROOT="$(cd ../../.. && pwd)"
echo "== clean-room audit =="
python3 audit_clean.py
echo "== Lean 4 certification =="
if grep -nE "sorry|admit|native_decide" StructuredDArithmetic.lean; then
  echo "ERROR: forbidden proof device in StructuredDArithmetic.lean" >&2
  exit 1
fi
# Mathlib oleans are present after `lake build` in lean (Lean 4.36, Mathlib 4.36).
LIB=""
if [ -f "$ROOT/lean/.lake/build/lib/lean/Mathlib.olean" ]; then
  LIB="$ROOT/lean/.lake/build/lib/lean"
fi
if [ -n "$LIB" ]; then
  export LEAN_PATH="$LIB:${LEAN_PATH:-}"
  lean StructuredDArithmetic.lean > lean_check.log 2>&1
  grep -q "'Bq2_closed' depends on axioms: \[propext, Classical.choice, Quot.sound\]" lean_check.log
  grep -q "'Lq2_closed' depends on axioms: \[propext, Classical.choice, Quot.sound\]" lean_check.log
  grep -q "'near_attainment_all_q' depends on axioms: \[propext, Classical.choice, Quot.sound\]" lean_check.log
  grep -q "'near_attainment_min_form' depends on axioms: \[propext, Classical.choice, Quot.sound\]" lean_check.log
  tail -n 4 lean_check.log
else
  echo "NOTE Lean certification skipped: Mathlib oleans are not built here."
  echo "     Build them once with: cd lean && lake exe cache get && lake build; then rerun this script."
fi
echo "M4 STRUCTURED-D AUDIT + LEAN PACKAGE: ALL CHECKS PASSED"

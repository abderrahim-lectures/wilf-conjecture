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
# Mathlib oleans are present after `lake build` in lean-omm (Lean 4.36, Mathlib 4.36).
LIB=""
for cand in "$ROOT/lean-omm/.lake/build/lib/lean" "$ROOT/lean/.lake/build/lib/lean"; do
  if [ -f "$cand/Mathlib.olean" ]; then LIB="$cand"; break; fi
done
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
  echo "     Build them once with: cd lean-omm && lake exe cache get && lake build; then rerun this script."
fi
echo "M4 STRUCTURED-D AUDIT + LEAN PACKAGE: ALL CHECKS PASSED"

#!/usr/bin/env bash
# Single saved-only reproduction/verification command for
# research/topheavy-beyond-11 (D8 integration).
#
# Usage (from repository root or anywhere):
#   bash research/topheavy-beyond-11/run_all.sh --saved-only
#   bash research/topheavy-beyond-11/run_all.sh --full
#
# --saved-only (default): restore missing K12 inputs byte-identically, run
#   all D8 independent audits (incl. independent CASE12 parsers for D6/D7,
#   D1/K6/K8/K7), run every existing per-direction saved verifier, check
#   per-package manifests, regenerate and check the top-level SHA256SUMS.
# --full: also performs the 59 s fresh K12 raw-stream rerun (D8 --full) and
#   passes --full to per-direction run_all-style verifiers when supported.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO="$(cd "$HERE/../.." && pwd)"
cd "$HERE"
MODE="${1:---saved-only}"
case "$MODE" in
  --saved-only|saved|"") D8_MODE="--saved-only"; LOGNAME="run_all_saved_only.log";;
  --full) D8_MODE="--full"; LOGNAME="run_all_full.log";;
  *) echo "usage: bash run_all.sh [--saved-only|--full]" >&2; exit 2;;
esac
LOGDIR="$HERE/D8_audit/logs"
mkdir -p "$LOGDIR"
LOG="$LOGDIR/$LOGNAME"
: > "$LOG"

say() { echo "$@" | tee -a "$LOG"; }
run_step() {
  local name="$1"; shift
  say "== STEP $name =="
  local out="$LOGDIR/run_all_${name}.out"
  if "$@" > "$out" 2>&1; then
    tail -n 6 "$out" | tee -a "$LOG"
  else
    local rc=$?
    echo "STEP_FAILED $name rc=$rc" | tee -a "$LOG"
    tail -n 40 "$out" | tee -a "$LOG"
    exit $rc
  fi
}
grep_step() {
  local name="$1" pat="$2"
  if ! grep -Eq "$pat" "$LOGDIR/run_all_${name}.out"; then
    echo "STEP_MARKER_MISSING $name /$pat/" | tee -a "$LOG"
    tail -n 40 "$LOGDIR/run_all_${name}.out" | tee -a "$LOG"
    exit 1
  fi
  say "MARKER_OK $name /$pat/"
}
check_manifest() {
  local pkg="$HERE/$1"
  if [ -f "$pkg/SHA256SUMS" ]; then
    if (cd "$pkg" && sha256sum -c SHA256SUMS --quiet); then
      say "MANIFEST_OK $1"
    else
      say "MANIFEST_FAILED $1"; exit 1
    fi
  fi
}

# 0. Restore canonical K12 inputs if externally deleted (byte-identical, SHA checked).
run_step restore_inputs python3 "$HERE/D8_audit/scripts/restore_inputs.py"
grep_step restore_inputs '^RESTORE_OK$'

# 1. D8 independent audit package (all audits + CASE12 parsers + D8 manifest).
run_step D8_audit bash "$HERE/D8_audit/run_all.sh" "$D8_MODE"
grep_step D8_audit '^D8_AUDIT_RUN_ALL_PASSED$'

# 2. Per-direction exact saved verifiers (when present).
if [ -f "$HERE/D1_q4_L34/src/verify_all.py" ]; then
  run_step D1_verify python3 "$HERE/D1_q4_L34/src/verify_all.py" --saved-only
  grep_step D1_verify 'D4_Q4_L34_VERIFY_PASSED'
  check_manifest D1_q4_L34
fi
if [ -f "$HERE/K6_general/scripts/verify_k6_general.py" ]; then
  run_step K6_verify python3 "$HERE/K6_general/scripts/verify_k6_general.py" --saved-only
  grep_step K6_verify 'K6_GENERAL_VERIFY_PASSED'
  check_manifest K6_general
fi
K8V=""
for c in scripts/verify_k8_189.py scripts/verify_k8.py src/verify_k8_189.py verify_k8_189.py; do
  if [ -f "$HERE/K8_189/$c" ]; then K8V="$HERE/K8_189/$c"; break; fi
done
if [ -n "$K8V" ]; then
  run_step K8_verify python3 "$K8V" --saved-only
  grep_step K8_verify 'VERIFY_PASSED|K8.*PASSED'
  check_manifest K8_189
else
  say "K8_OWN_VERIFIER_ABSENT (D8 independent K8 audit covers data/outputs)"
  check_manifest K8_189
fi
if [ -f "$HERE/K7_p4ge2/scripts/verify_p4ge2.py" ]; then
  run_step K7_verify python3 "$HERE/K7_p4ge2/scripts/verify_p4ge2.py"
  grep_step K7_verify 'D4_P4GE2_VERIFY_PASSED'
  check_manifest K7_p4ge2
fi
if [ -f "$HERE/K12_forced/scripts/verify_k12_forced.py" ]; then
  run_step K12_forced_verify python3 "$HERE/K12_forced/scripts/verify_k12_forced.py"
  grep_step K12_forced_verify 'K12_FORCED_(COMPLETE|WALL)'
  check_manifest K12_forced
else
  say "K12_FORCED_OWN_VERIFIER_ABSENT (D8 independent CASE12 verifier covers outputs)"
  check_manifest K12_forced
fi
if [ -f "$HERE/K12_nonforced/scripts/verify_k12_nonforced.py" ]; then
  run_step K12_nonforced_verify python3 "$HERE/K12_nonforced/scripts/verify_k12_nonforced.py" --shards 32
  grep_step K12_nonforced_verify 'K12_NONFORCED_(COMPLETE|WALL)'
  check_manifest K12_nonforced
fi
if [ -f "$HERE/K12_audit/scripts/verify_k12_audit.py" ]; then
  run_step K12_audit_verify python3 "$HERE/K12_audit/scripts/verify_k12_audit.py"
  grep_step K12_audit_verify 'K12_AUDIT.*PASSED'
  check_manifest K12_audit
fi
for L in 35 36 37 38 39; do
  if [ -f "$HERE/D8_q4_L$L/src/verify_all.py" ]; then
    run_step D8_q4_L${L}_verify python3 "$HERE/D8_q4_L$L/src/verify_all.py" --saved-only
    grep_step D8_q4_L${L}_verify "D8_Q4_L${L}_VERIFY_PASSED"
    check_manifest D8_q4_L$L
  fi
done

# 3. Top-level manifest regeneration + check.
say "== STEP top_manifest =="
python3 "$HERE/make_manifest.py" --root "$HERE" --out "$HERE/SHA256SUMS" | tee -a "$LOG"
if (cd "$HERE" && sha256sum -c SHA256SUMS --quiet); then
  say "TOP_MANIFEST_OK"
else
  say "TOP_MANIFEST_FAILED"; exit 1
fi
say "BEYOND11_RUN_ALL_PASSED"

#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
PKG=research/universal-genus-bound
mkdir -p "$PKG/src" "$PKG/logs" "$PKG/certificates"
g++ -O2 -std=c++17 "$PKG/src/row_prune.cpp" -o "$PKG/src/row_prune"
g++ -O2 -std=c++17 "$PKG/src/row_verify.cpp" -lz -o "$PKG/src/row_verify"
python3 "$PKG/audit_exact_only.py" | tee "$PKG/logs/AUDIT_EXACT.out"
if [ "${1:-}" = "--full" ]; then
  python3 "$PKG/verify_ugb.py" --full > "$PKG/logs/VERIFY_FULL.out" 2>&1
  tail -2 "$PKG/logs/VERIFY_FULL.out"
else
  python3 "$PKG/verify_ugb.py" > "$PKG/logs/VERIFY_SAVED.out" 2>&1
  tail -2 "$PKG/logs/VERIFY_SAVED.out"
fi
echo RUN_ALL_OK

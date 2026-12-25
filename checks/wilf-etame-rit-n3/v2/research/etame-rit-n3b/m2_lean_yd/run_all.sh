#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 - <<'PY'
import re
s=open('RITY.lean').read(); s2=re.sub(r'/-.*?-/', '', s, flags=re.S); s2=re.sub(r'--[^\n]*', '', s2)
assert not re.search(r'\b(sorry|admit)\b', s2)
assert 'native_decide' not in s2
PY
tmp=$(mktemp -d ./.rerun.XXXXXX)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$LEAN_PATH:$PWD"
lean -o "$tmp/RITY.olean" RITY.lean > "$tmp/build.log" 2>&1
LEAN_PATH="$LEAN_PATH:$tmp" lean CheckYd.lean > "$tmp/check.log" 2>&1
cat "$tmp/check.log"
grep -q "depends on axioms" "$tmp/check.log"
if grep -E "depends on axioms: \[[^]]*(sorryAx|Lean\.ofReduceBool)" "$tmp/check.log"; then exit 1; fi
test "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' "$tmp/check.log")" -eq 11
echo "ALL M2 LEAN YD CHECKS PASSED"

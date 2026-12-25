#!/usr/bin/env bash
# Coordinator reproduction command for the m6 (swarm smy29v7ul) Lean layer.
set -euo pipefail
cd "$(dirname "$0")"
python3 - <<'PY'
import re
s=open('RITAnalytic.lean').read()
s=re.sub(r'/-.*?-/', '', s, flags=re.S)
s=re.sub(r'--[^\n]*', '', s)
if re.search(r'\b(sorry|admit)\b', s):
    raise SystemExit('FORBIDDEN sorry/admit found in code')
PY
lean RITAnalytic.lean > lean_rerun.log 2>&1
grep -q "depends on axioms: \[propext, Classical.choice, Quot.sound\]" lean_rerun.log
if grep -E "depends on axioms: \[[^]]*(sorryAx|Lean\.ofReduceBool)" lean_rerun.log; then
  echo "NONSTANDARD AXIOM" >&2; exit 1
fi
cmp <(grep "depends on axioms" lean_rerun.log) <(grep "depends on axioms" lean_output.txt)
sha256sum RITAnalytic.lean lean_output.txt
echo "M6 LEAN CHECKS PASSED"

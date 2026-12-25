#!/usr/bin/env bash
# Coordinator reproduction command for the integrated P_r Lean package.
set -euo pipefail
cd "$(dirname "$0")"
python3 - <<'PY'
import re,glob
for f in ['RITBase.lean','PFamily.lean','PFamMatching.lean']:
    s=open(f).read()
    s=re.sub(r'/-.*?-/', '', s, flags=re.S); s=re.sub(r'--[^\n]*', '', s)
    assert not re.search(r'\b(sorry|admit)\b', s), f
    assert 'native_decide' not in s, f
PY
tmp=$(mktemp -d ./.rerun.XXXXXX)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$LEAN_PATH:$PWD"
lean -o "$tmp/RITBase.olean" RITBase.lean > "$tmp/base.log" 2>&1
LEAN_PATH="$LEAN_PATH:$tmp" lean -o "$tmp/PFamily.olean" PFamily.lean > "$tmp/pfam.log" 2>&1
LEAN_PATH="$LEAN_PATH:$tmp" lean -o "$tmp/PFamMatching.olean" PFamMatching.lean > "$tmp/matching.log" 2>&1
cat "$tmp/base.log" "$tmp/pfam.log" "$tmp/matching.log" > "$tmp/all.log"
grep -q "depends on axioms" "$tmp/all.log"
if grep -E "depends on axioms: \[[^]]*(sorryAx|Lean\.ofReduceBool)" "$tmp/all.log"; then exit 1; fi
grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$tmp/all.log"
python3 check_vm_small.py > "$tmp/vm.out"
diff exact_vm_small.out "$tmp/vm.out"
echo "ALL M1 LEAN PR CHECKS PASSED"

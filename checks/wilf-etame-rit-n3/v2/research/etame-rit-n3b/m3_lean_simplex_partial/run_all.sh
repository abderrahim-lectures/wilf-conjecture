#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d ./.rerun.XXXXXX)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$LEAN_PATH:$PWD:$tmp"
lean -o "$tmp/RITBase.olean" RITBase.lean > "$tmp/base.log" 2>&1
LEAN_PATH="$LEAN_PATH:$tmp" lean -o "$tmp/Dev.olean" Dev.lean > "$tmp/dev.log" 2>&1
LEAN_PATH="$LEAN_PATH:$tmp" lean CheckAPI.lean > "$tmp/api.log" 2>&1
grep -q "depends on axioms" "$tmp/base.log"
echo "M3 LEAN SIMPLEX PARTIAL CHECKS PASSED"

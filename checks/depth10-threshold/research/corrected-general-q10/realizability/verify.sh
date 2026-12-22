#!/usr/bin/env bash
# Single reproduction command for m7 (d7) realizability package.
# Run from the repo root:  bash .ultramath/smxwhupda/m7/verify.sh
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p logs
python3 src/families.py > logs/families.out
python3 src/families_general.py > logs/families_general.out
python3 src/build_witnesses.py > logs/build_witnesses.out
python3 src/verify_lemmas.py > logs/verify_lemmas.out
cat logs/families.out logs/families_general.out logs/build_witnesses.out logs/verify_lemmas.out
echo "M7 REALIZABILITY PACKAGE: ALL CHECKS PASSED"

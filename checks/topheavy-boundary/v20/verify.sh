#!/usr/bin/env bash
# Reproduce the exact verification of the Paper 15 v20 results: the
# concentrated depth-four classifications at K=9 (Theorem thm:k9complete) and
# K=11 (Theorem thm:k11complete) are complete.
# Needs python3 only; all assertions use exact integers and SHA-256.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
python3 -I verify_v20.py

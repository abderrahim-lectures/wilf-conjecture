#!/usr/bin/env bash
# Reproduce the exact verification of the K=11 forced-both exclusion
# (Paper 15 v19 Theorem thm:k11forced).
# Checks the pinned source and data, rebuilds the case list from the canonical
# data, reads all 16 shard outputs, rebuilds search_k11_gen from source, and
# reruns the two brute controls and the 15-case sample.  Needs python3 and g++.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
python3 verify_v19.py

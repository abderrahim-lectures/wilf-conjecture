#!/usr/bin/env bash
# Reproduce the exact verification of the direct Kunz cell (q,m)=(10,37)
# (Paper 15 v18 Theorem thm:directsearch1037).
# Checks the saved exact artifacts (280 shard manifests, meta, 280 canonical
# shard logs, 190 new run logs, positive controls), rebuilds fast_search and
# verify_rows from the committed exact sources, and reruns the control shard
# s_0205 (500,000 rows, 11,648,662 nodes). Needs python3 and g++.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
python3 verify_v18.py

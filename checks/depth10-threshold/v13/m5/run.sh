#!/usr/bin/env bash
# Single reproduction command for the Boolean truncation-defect package
# (member m5, swarm smxyigmus, direction d6).
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
python3 verify.py

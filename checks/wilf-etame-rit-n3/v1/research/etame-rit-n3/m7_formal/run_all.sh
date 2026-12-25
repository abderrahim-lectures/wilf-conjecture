#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify_small.py
python3 verify_d4.py
lean lean/RIT3.lean
python3 make_manifest.py

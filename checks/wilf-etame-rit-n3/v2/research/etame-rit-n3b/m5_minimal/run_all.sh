#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify_all.py
python3 t3free_fast.py 60

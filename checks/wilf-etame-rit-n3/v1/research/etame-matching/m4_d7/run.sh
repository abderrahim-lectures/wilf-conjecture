#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify.py
python3 betti.py
echo "D7 RUN COMPLETE"

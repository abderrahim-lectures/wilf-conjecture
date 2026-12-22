#!/usr/bin/env bash
# Single-command exact reproduction for the residual q=11,12 certificates.
set -euo pipefail
cd "$(dirname "$0")"
PROCS="${PROCS:-4}"
python3 verify_all.py --procs "$PROCS"

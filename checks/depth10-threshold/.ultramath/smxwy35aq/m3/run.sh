#!/bin/sh
# Single-command reproduction for m3/d5 boundary defect work.
set -e
cd "$(dirname "$0")"
python3 check_boundary.py "$@"
python3 general_defect_check.py

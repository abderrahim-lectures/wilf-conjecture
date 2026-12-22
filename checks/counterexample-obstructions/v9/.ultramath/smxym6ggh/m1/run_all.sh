#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 scripts/verify_closure_delta41.py
python3 scripts/closure_barrier.py 20
python3 scripts/kneser_filter.py 41

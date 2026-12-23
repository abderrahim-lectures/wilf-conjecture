#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 verify.py | tee logs/verify.log
sha256sum -c SHA256SUMS
echo FORMAL_K9_RUN_ALL_PASSED

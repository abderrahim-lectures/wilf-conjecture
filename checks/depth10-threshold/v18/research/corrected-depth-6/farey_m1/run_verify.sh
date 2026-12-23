#!/bin/sh
# Single reproduction command for member m1's Farey-exception package.
set -eu
cd "$(dirname "$0")"
python3 work/verify_farey_final.py
sha256sum -c work/SHA256SUMS.txt

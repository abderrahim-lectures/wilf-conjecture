#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
rm -f SHA256SUMS
find . -path ./.scratch -prune -o -type f ! -name '*.pyc' ! -path '*/__pycache__/*' -print \
  | LC_ALL=C sort | xargs sha256sum > SHA256SUMS
echo "SHA256SUMS entries: $(wc -l < SHA256SUMS)"

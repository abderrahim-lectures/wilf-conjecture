#!/usr/bin/env bash
# Single reproduction/verification command for member m2 (swarm smxym6ggh).
# Run from the repository root or from this directory.
set -euo pipefail
cd "$(dirname "$0")"
python3 verify_delta41.py | tee logs/verify_delta41.out
python3 verify_delta42.py | tee logs/verify_delta42.out
sha256sum -c SHA256SUMS

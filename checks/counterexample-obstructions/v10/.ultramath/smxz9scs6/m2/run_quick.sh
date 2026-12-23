#!/usr/bin/env bash
# Quick reproduction for member m2 (swarm smxz9scs6): skips only the full
# 901,722-status verify_delta44_presat.py re-derivation; checks partition DP,
# extensions, timing sample, regional sample and SHA manifest (~8-12 min shared).
set -euo pipefail
cd "$(dirname "$0")"
python3 scripts/check_delta44_partition_count.py | tee logs/check_delta44_partition_count.out
python3 scripts/verify_delta44_extensions.py | tee logs/verify_delta44_extensions.out
python3 scripts/verify_delta44_sample.py | tee logs/verify_delta44_sample.out
python3 scripts/verify_delta44_regional_sample.py | tee logs/verify_delta44_regional_sample.out
sha256sum -c SHA256SUMS
echo "ALL ULTRAMATH SMXZ9SCS6 M2 DELTA44 QUICK CHECKS PASSED"

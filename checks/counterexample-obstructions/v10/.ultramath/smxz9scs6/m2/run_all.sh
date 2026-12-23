#!/usr/bin/env bash
# Single full reproduction command for member m2 (swarm smxz9scs6) direction d5.
# Runs all exact verifiers including the full 901,722-status Delta=44 pre-SAT
# re-derivation (~20-25 min under shared VM load) and SHA manifest check.
set -euo pipefail
cd "$(dirname "$0")"
python3 scripts/check_delta44_partition_count.py | tee logs/check_delta44_partition_count.out
python3 scripts/verify_delta44_presat.py | tee logs/verify_delta44_presat.out
python3 scripts/verify_delta44_extensions.py | tee logs/verify_delta44_extensions.out
python3 scripts/verify_delta44_sample.py | tee logs/verify_delta44_sample.out
python3 scripts/verify_delta44_regional_sample.py | tee logs/verify_delta44_regional_sample.out
sha256sum -c SHA256SUMS
echo "ALL ULTRAMATH SMXZ9SCS6 M2 DELTA44 CHECKS PASSED"

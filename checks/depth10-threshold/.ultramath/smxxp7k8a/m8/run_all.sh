#!/usr/bin/env bash
# Single reproduction command for the m8 completion-frontier certificates.
#
#   bash run_all.sh            # re-scan, re-solve (parallel cadical) and re-verify (~1.5-2 h)
#   bash run_all.sh --verify-only   # only re-verify the saved certificates (~50 min)
#
# Everything is exact integer arithmetic; cadical is used only as an exact
# UNSAT oracle for the finite Kunz CNF instances.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
mkdir -p .scratch
command -v cadical >/dev/null || { echo "cadical not found in PATH" >&2; exit 1; }
PROCS="${PROCS:-3}"

if [ "${1:-}" != "--verify-only" ]; then
  python3 run_layers.py certs_layer1  "$PROCS" 300 10,42 11,45 12,49 13,50 14,53 15,56 16,59 17,62 18,65
  python3 run_layers.py certs_layer2  "$PROCS" 300 10,43 11,46 12,50 13,51 14,54 15,57 16,60 17,63 18,66
  python3 run_layers.py certs_mid42   "$PROCS" 300 19,80 20,82 21,84 22,86 23,88 24,90 25,92
  python3 run_layers.py certs_layer3  "$PROCS" 300 10,44 11,47 12,51 13,52 14,55 15,58 16,61 17,64 18,67
fi

python3 verify_all.py --procs "$PROCS" certs_layer1 certs_layer2 certs_mid42 certs_layer3
echo "ALL M8 COMPLETION-FRONTIER CHECKS PASSED"

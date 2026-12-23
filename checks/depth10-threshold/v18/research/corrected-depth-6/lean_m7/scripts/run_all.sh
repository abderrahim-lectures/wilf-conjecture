#!/usr/bin/env bash
# Full reproduction: kernel-check the Lean soundness proof, rebuild both
# native Lean checkers from source, then verify the depth-27 package and
# the depth-28 margin reduction exactly. No Python/Fraction is used in any
# certificate assertion here.
set -euo pipefail
HERE="$(cd "$(dirname "$0")/.." && pwd)"
cd "$HERE"
if [ "${SKIP_BUILD:-0}" != "1" ]; then
  lean lean/DualSoundness.lean | tee results/dual_soundness_check.log
  lean -c lean/CertCheck.c lean/CertCheck.lean
  /opt/lean/bin/leanc -O2 lean/CertCheck.c -o lean/certcheck
  lean -c lean/PackageCheck.c lean/PackageCheck.lean
  /opt/lean/bin/leanc -O2 lean/PackageCheck.c -o lean/pkgcheck
fi
bash scripts/run_fast.sh

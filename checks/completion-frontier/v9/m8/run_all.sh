#!/usr/bin/env bash
# Single reproduction command for the m8 d7 next-layer completion certificates.
#
#   bash run_all.sh                 # scan, filter, apply extra_filter, solve
#                                   # missing tasks, then verify sample 50
#   bash run_all.sh --verify-only   # verifier only (full scan/filter/coverage
#                                   # plus deterministic sample; ~2.5 min)
#   bash run_all.sh --verify-all    # verifier re-solving EVERY saved task
#                                   # (slow; exact cadical UNSAT re-check)
#
# All certificate arithmetic is exact Python integer arithmetic; cadical is
# used only as an exact UNSAT oracle for the finite Kunz CNFs.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
mkdir -p .scratch certs_next
MODE="${1:-all}"
if [ "$MODE" != "--verify-only" ] && [ "$MODE" != "--verify-all" ]; then
  python3 scan_only.py next_residuals.jsonl | tee next_scan.log
  python3 filter_next.py next_residuals.jsonl next_filtered.jsonl | tee next_filter.log
  python3 apply_extra.py | tee extra_filter_apply.log
  python3 run_filtered.py certs_next --max-secs 100000
fi
if [ "$MODE" = "--verify-all" ]; then
  python3 verify_next.py --sample -1
else
  python3 verify_next.py --sample 50
fi
echo "ALL M8 D7 NEXT-LAYER CHECKS PASSED"

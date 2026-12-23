#!/usr/bin/env bash
# Single reproduction command for the independent D5/D9 wall and aggregation
# verifier package (research/topheavy-beyond-10/D5D9_verify).
#
# Usage (from anywhere):
#   bash research/topheavy-beyond-10/D5D9_verify/run_all.sh [MODE]
# MODE:
#   --saved-only (default)  exact snapshot verification from saved artifacts:
#                           D5: manifest/inputs/outputs/aggregation/controls;
#                           D9: sources+immutable manifest, meta/manifests,
#                           present row shards (sizes only), all logs,
#                           aggregate cross-check, saved+live positive controls.
#   --deep                  as above plus full live rehash of all 280 D9 row
#                           shards (requires all 280 present) and verify_rows
#                           on s_0000.
#   --full                  --deep plus live rerun of the lightest completed D9
#                           shard (field-exact comparison with its saved log).
#   --no-controls           skip the live positive-control reruns.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HERE"
mkdir -p logs
MODE="${1:---saved-only}"
D5_ARGS=()
D9_ARGS=()
case "$MODE" in
  --saved-only) ;;
  --deep) D9_ARGS+=(--deep) ;;
  --full) D9_ARGS+=(--deep --with-rerun) ;;
  --no-controls) D5_ARGS+=(--no-controls); D9_ARGS+=(--no-controls) ;;
  *) echo "unknown mode $MODE" >&2; exit 2 ;;
esac
if [ "$MODE" != "--no-controls" ]; then :; fi
python3 verify_d5_wall.py ${D5_ARGS[@]+"${D5_ARGS[@]}"} > logs/verify_d5_wall.out 2>&1 || {
  rc=$?; cat logs/verify_d5_wall.out; exit $rc; }
python3 verify_d9_wall.py ${D9_ARGS[@]+"${D9_ARGS[@]}"} > logs/verify_d9_wall.out 2>&1 || {
  rc=$?; cat logs/verify_d9_wall.out; exit $rc; }
echo "===== D5 (q,|L|)=(5,38) independent verification ====="
grep -E '^(SOURCES_OK|CORE_ARTIFACTS_OK|INPUT_MANIFEST_OK|CHUNK_OUTPUTS|COMPLETED_RANGES|CANONICAL_COMPLETED_SHA256|CHUNK_OUT_MANIFEST_SHA256|MERGE_FILES_EXACT|D5_WALL_STATUS|SAMPLE_CONTROLS_OK|PRUNED_VS_UNPRUNED_CONTROL_OK|D5_INDEPENDENT_VERIFY_PASSED)' logs/verify_d5_wall.out || true
echo "===== D9 (q,m)=(10,37) independent verification ====="
grep -E '^(SOURCES_BINARIES_OK|D9_PRIOR_SHARD_DIR_READY|ROW_SHARDS_|SEARCH_LOGS|PRESENT_RANGES|CANONICAL_LOG_SHA256|LOG_MANIFEST_SHA256|AGGREGATE_|D9_WALL_STATUS|SHA256SUMS_LOGS_FILE|POSITIVE_CONTROLS_|LIVE_SHARD_RERUN_OK|D9_INDEPENDENT_VERIFY_PASSED)' logs/verify_d9_wall.out || true
python3 make_manifest.py
sha256sum -c SHA256SUMS --quiet
echo "D5D9_INDEPENDENT_VERIFY_PASSED"

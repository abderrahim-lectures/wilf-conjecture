#!/bin/bash
# Deterministic resumable runner for K=11 nonforced exact search.
# Engine: bin/search_k11_gen (compiled from scripts/search_k11_gen.cpp,
# source SHA 129806a2..., binary SHA 39655c20...).
# Cases: data/k11_nonforced_cases.txt (129,065 search-ready rows, dmax=0).
# Allowed: data/k11_nonforced_allowed.txt (627,998 rows; max group 95).
# Sharding: nonempty-line index idx % NUM_SHARDS == shard_idx, NUM_SHARDS=16.
# Output: outputs/nonforced_shards/shard_XX_of_16.txt (CASE11 lines, one per completed key).
# Resumable: engine skips keys already present; repair_shard.py drops only a
# trailing partial line from an interrupted write and rejects duplicates.
set -euo pipefail
cd "$(dirname "$0")/.."
NUM_SHARDS=${NUM_SHARDS:-32}
FIRST=${FIRST:-0}
LAST=${LAST:-$((NUM_SHARDS-1))}
CASES=${CASES:-data/k11_nonforced_cases.txt}
ALLOW=${ALLOW:-data/k11_nonforced_allowed.txt}
OUTDIR=${OUTDIR:-outputs/nonforced_shards}
LOGDIR=${LOGDIR:-logs/nonforced}
mkdir -p "$OUTDIR" "$LOGDIR"
for idx in $(seq "$FIRST" "$LAST"); do
  XX=$(printf "%02d" "$idx")
  out="$OUTDIR/shard_${XX}_of_${NUM_SHARDS}.txt"
  log="$LOGDIR/shard_${XX}_of_${NUM_SHARDS}.log"
  python3 scripts/repair_shard.py "$out" > "$log.repair" 2>&1
  t0=$(date +%s.%N)
  ./bin/search_k11_gen --batch "$CASES" "$ALLOW" "$out" "$idx" "$NUM_SHARDS" > "$log.stdout" 2> "$log.stderr"
  t1=$(date +%s.%N)
  python3 - "$out" "$log" "$idx" "$NUM_SHARDS" "$t0" "$t1" <<'PY'
import os, re, sys, hashlib
out, log, idx, n, t0, t1 = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]), float(sys.argv[6])
lines = 0
nodes = 0
capped = 0
keys = set()
pat = re.compile(r"^CASE11 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$")
with open(out) as f:
    for ln in f:
        m = pat.match(ln.strip())
        assert m, ln
        a2, a3, a4, de, rho, p4, dmax, nd, lv, fd = map(int, m.groups()[:10])
        keys.add((a2, a3, a4, de, rho, p4))
        nodes += nd
        if "CAPPED" in m.group(12):
            capped += 1
        lines += 1
h = hashlib.sha256(open(out, "rb").read()).hexdigest()
with open(log, "w") as f:
    f.write("shard=%d of %d lines=%d unique_keys=%d nodes=%d capped=%d wall_ms=%d sha256=%s\n" %
            (idx, n, lines, len(keys), nodes, capped, int(round((t1 - t0) * 1000)), h))
    f.write(open(log + ".stderr").read() if os.path.exists(log + ".stderr") else "")
print("shard %02d/%d lines=%d unique=%d nodes=%d capped=%d wall_ms=%d" %
      (idx, n, lines, len(keys), nodes, capped, int(round((t1 - t0) * 1000))))
PY
  cat "$log.repair" >> "$log"
done
echo "RUN_FORCED_SHARDS_DONE first=$FIRST last=$LAST n=$NUM_SHARDS"

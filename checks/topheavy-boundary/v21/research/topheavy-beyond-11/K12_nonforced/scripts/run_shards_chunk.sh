#!/bin/bash
# Run deterministic contiguous shards of K=12 nonforced search for TIME_BUDGET seconds.
# Usage: run_shards_chunk.sh [TIME_BUDGET]   (default 540)
# Resumable: engine skips already-completed keys in each shard output file.
set -uo pipefail
cd "$(dirname "$0")/.."
BUDGET=${1:-540}
NS=${NS:-32}
CASEDIR=${CASEDIR:-work/shards}
ALLOW=${ALLOW:-data/k12_nonforced_allowed.txt}
OUTDIR=${OUTDIR:-outputs/nonforced_shards}
LOGDIR=${LOGDIR:-logs/nonforced_shards}
mkdir -p "$OUTDIR" "$LOGDIR"
T0=$(date +%s)
for ((s=0; s<NS; s++)); do
  XX=$(printf "%02d" "$s")
  cf="$CASEDIR/cases_${XX}_of_${NS}.txt"
  out="$OUTDIR/shard_${XX}_of_${NS}.txt"
  log="$LOGDIR/shard_${XX}_of_${NS}.log"
  [ -f "$cf" ] || { echo "MISSING $cf"; exit 2; }
  exp=$(wc -l < "$cf")
  python3 scripts/repair_shard.py "$out" > "$log.repair" 2>&1 || { echo "REPAIR_FAIL $XX"; exit 2; }
  done_n=$(wc -l < "$out" 2>/dev/null || echo 0)
  if [ "$done_n" -ge "$exp" ]; then continue; fi
  now=$(date +%s); rem=$((BUDGET - (now - T0)))
  if [ "$rem" -le 5 ]; then echo "CHUNK_BUDGET_EXHAUSTED at shard $XX done=$done_n/$exp"; exit 0; fi
  st=$(date +%s.%N)
  rc=0
  timeout "$rem" ./bin/search_k12_gen --batch "$cf" "$ALLOW" "$out" 0 1 > "$log.stdout" 2> "$log.stderr" || rc=$?
  en=$(date +%s.%N)
  python3 scripts/repair_shard.py "$out" > "$log.repair2" 2>&1 || { echo "REPAIR2_FAIL $XX"; exit 2; }
  done_n=$(wc -l < "$out" 2>/dev/null || echo 0)
  python3 - "$out" "$exp" "$s" "$NS" "$rc" "$st" "$en" "$log" <<'PY'
import os, re, sys, hashlib
out, exp, s, ns, rc, st, en, log = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), float(sys.argv[6]), float(sys.argv[7]), sys.argv[8]
pat = re.compile(r"^CASE12 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$")
lines=0; nodes=0; capped=0; keys=set()
with open(out) as f:
    for ln in f:
        m=pat.match(ln.strip()); assert m, ln
        a2,a3,a4,de,rho,p4,dmax,nd,lv,fd=map(int,m.groups()[:10])
        keys.add((a2,a3,a4,de,rho,p4)); nodes+=nd; lines+=1
        if "CAPPED" in m.group(12): capped+=1
h=hashlib.sha256(open(out,"rb").read()).hexdigest()
status="DONE" if lines>=exp else "PARTIAL"
wall=int(round((en-st)*1000))
with open(log,"a") as lf:
    lf.write("call wall_ms=%d rc=%d lines=%d/%d unique=%d nodes=%d capped=%d status=%s sha256=%s\n" %
             (wall, rc, lines, exp, len(keys), nodes, capped, status, h))
    if os.path.exists(log+".stderr"):
        err=open(log+".stderr").read()
        if err.strip(): lf.write(err[-2000:]+("\n" if not err.endswith("\n") else ""))
print("%s shard %02d/%d lines=%d/%d unique=%d nodes=%d capped=%d wall_ms=%d rc=%d" %
      (status, s, ns, lines, exp, len(keys), nodes, capped, wall, rc))
PY
  if [ "$done_n" -lt "$exp" ]; then echo "WALL_AT_SHARD $XX done=$done_n/$exp"; exit 0; fi
done
echo "ALL_SHARDS_DONE"

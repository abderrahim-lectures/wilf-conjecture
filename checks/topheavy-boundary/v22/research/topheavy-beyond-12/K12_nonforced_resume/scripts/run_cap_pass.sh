#!/bin/bash
# One node-cap screening pass CAP over all fixed shards (deterministic).
# Usage: run_cap_pass.sh CAP BUDGET_SECONDS
# Runs audited engine with per-case node cap CAP on each incomplete shard's
# proc-order cases file; completed (non-CAPPED) CASE12 lines are kept in the
# canonical shard output; CAPPED lines are removed (they are NOT results) and
# counted; capped keys remain residual for a later higher-cap pass.
set -uo pipefail
cd "$(dirname "$0")/.."
CAP=${1:?cap}
BUDGET=${2:-1200}
NS=${NS:-32}
ALLOW=${ALLOW:-data/k12_nonforced_allowed.txt}
OUTDIR=${OUTDIR:-outputs/nonforced_shards}
LOGDIR=${LOGDIR:-logs/nonforced_shards}
PROCDIR=${PROCDIR:-work/shards}
mkdir -p "$OUTDIR" "$LOGDIR" work/capped_state
T0=$(date +%s)
for ((s=0; s<NS; s++)); do
  XX=$(printf "%02d" "$s")
  cf="$PROCDIR/proc_${XX}_of_${NS}.txt"
  out="$OUTDIR/shard_${XX}_of_${NS}.txt"
  log="$LOGDIR/shard_${XX}_of_${NS}.log"
  marker="work/capped_state/shard_${XX}_cap${CAP}.done"
  exp=$(wc -l < "$cf")
  [ -f "$cf" ] || { echo "MISSING $cf"; exit 2; }
  if [ -f "$marker" ]; then continue; fi
  # clean any CAPPED lines first (should be none)
  python3 - "$out" <<'PY'
import os,sys
fn=sys.argv[1]
if not os.path.exists(fn): sys.exit(0)
lines=open(fn).read().splitlines()
keep=[l for l in lines if " CAPPED" not in l]
if len(keep)!=len(lines):
    tmp=fn+".tmp"
    open(tmp,"w").write("\n".join(keep)+("\n" if keep else ""))
    os.replace(tmp,fn)
PY
  done_n=$(wc -l < "$out" 2>/dev/null || echo 0)
  if [ "$done_n" -ge "$exp" ]; then continue; fi
  now=$(date +%s); rem=$((BUDGET - (now - T0)))
  if [ "$rem" -le 8 ]; then echo "CAP_PASS_BUDGET_EXHAUSTED cap=$CAP at shard $XX done=$done_n/$exp"; exit 0; fi
  st=$(date +%s.%N)
  rc=0
  timeout "$rem" ./bin/search_k12_gen --batch "$cf" "$ALLOW" "$out" 0 1 "$CAP" > "$log.stdout" 2> "$log.stderr" || rc=$?
  en=$(date +%s.%N)
  if [ "$rc" -eq 0 ]; then touch "$marker"; fi
  python3 - "$out" "$exp" "$s" "$NS" "$rc" "$st" "$en" "$log" "$CAP" <<'PY'
import os, re, sys, hashlib
out, exp, s, ns, rc, st, en, log, cap = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), float(sys.argv[6]), float(sys.argv[7]), sys.argv[8], int(sys.argv[9])
lines=open(out).read().splitlines() if os.path.exists(out) else []
keep=[]; capped=0
for ln in lines:
    if " CAPPED" in ln: capped+=1
    else: keep.append(ln)
if capped:
    tmp=out+".tmp"
    with open(tmp,"w") as f:
        for ln in keep: f.write(ln+"\n")
    os.replace(tmp,out)
pat = re.compile(r"^CASE12 (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) dmax=(\d+) nodes=(\d+) leaves=(\d+) found=(\d+) D=\[([0-9,]+)\](.*)$")
nodes=0; keys=set(); leaves=0; found=0
for ln in keep:
    m=pat.match(ln); assert m, ln
    a2,a3,a4,de,rho,p4,dmax,nd,lv,fd=map(int,m.groups()[:10])
    keys.add((a2,a3,a4,de,rho,p4)); nodes+=nd; leaves+=lv; found+=fd
h=hashlib.sha256(open(out,"rb").read()).hexdigest() if os.path.exists(out) else "ABSENT"
wall=int(round((en-st)*1000))
status="DONE" if len(keep)>=exp else "PARTIAL"
with open(log,"a") as lf:
    lf.write("cap=%d wall_ms=%d rc=%d lines=%d/%d unique=%d nodes=%d capped_removed=%d leaves=%d found=%d status=%s sha256=%s\n" %
             (cap, wall, rc, len(keep), exp, len(keys), nodes, capped, leaves, found, status, h))
print("CAP%d %s shard %02d/%d lines=%d/%d nodes=%d capped=%d wall_ms=%d rc=%d" %
      (cap, status, s, ns, len(keep), exp, nodes, capped, wall, rc))
PY
done
echo "CAP_PASS_DONE cap=$CAP"

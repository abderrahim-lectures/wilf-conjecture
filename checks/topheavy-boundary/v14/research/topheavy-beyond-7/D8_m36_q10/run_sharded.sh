#!/usr/bin/env bash
# Deterministic sharded/resumable exact search driver for fixed-(q,m) row lists.
# Each shard is processed by the unmodified accepted-semantics fast_search
# binary (mode 1, exact integer arithmetic).  Completed shard logs are reused;
# partially written logs use a .tmp name and are ignored on resume.
# Usage: run_sharded.sh q listfile tag [chunk_lines] [threads]
#   tag names work/<tag>/shards_<q> and work/<tag>/logs_<q>.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
q="$1"; list="$2"; tag="$3"
chunk="${4:-500000}"; thr="${5:-2}"
base="$(basename "$list")"
sharddir="$HERE/work/$tag/shards_${base%.txt}"
outdir="$HERE/work/$tag/logs_${base%.txt}"
mkdir -p "$sharddir" "$outdir"

if [ ! -f "$sharddir/.split_done" ]; then
  rm -f "$sharddir"/s_*.txt "$sharddir"/.split_done
  split -l "$chunk" -d -a 4 --additional-suffix=.txt "$list" "$sharddir/s_"
  ( cd "$sharddir" && sha256sum s_*.txt > SHA256SUMS )
  touch "$sharddir/.split_done"
fi

# verify shard manifest
( cd "$sharddir" && sha256sum -c SHA256SUMS >/dev/null )

shopt -s nullglob
shards=( "$sharddir"/s_*.txt )
shopt -u nullglob
n=${#shards[@]}
i=0
for f in "${shards[@]}"; do
  i=$((i+1))
  bn="$(basename "$f" .txt)"
  log="$outdir/${bn}.out"
  nlines="$(wc -l < "$f")"
  if [ -f "$log" ]; then
    # complete iff exactly one DONE line with matching q/rows and no COUNTEREXAMPLE
    if python3 - "$log" "$q" "$nlines" <<'PY'
import re,sys
p,q,nl=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
lines=[l.rstrip('\n') for l in open(p)]
d=[l for l in lines if l.startswith('DONE ')]
ok=len(d)==1
if ok:
    m=re.match(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)',d[0])
    ok=bool(m) and int(m.group(1))==q and int(m.group(2))==nl
if ok:
    ok = not any(l.startswith('COUNTEREXAMPLE') or l.startswith('ROW ') for l in lines)
sys.exit(0 if ok else 1)
PY
    then
      continue
    fi
  fi
  tmp="$outdir/.${bn}.tmp"
  OMP_NUM_THREADS="$thr" "$HERE/bin/fast_search" "$q" "$f" 1 > "$tmp"
  # require the expected single DONE line before accepting
  python3 - "$tmp" "$q" "$nlines" <<'PY'
import re,sys
p,q,nl=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
lines=[l.rstrip('\n') for l in open(p)]
d=[l for l in lines if l.startswith('DONE ')]
assert len(d)==1, ('expected one DONE line',p,len(d))
m=re.match(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)',d[0])
assert m, ('bad DONE',d[0])
assert int(m.group(1))==q and int(m.group(2))==nl, ('mismatch',d[0],q,nl)
PY
  mv "$tmp" "$log"
  if [ $((i % 10)) -eq 0 ] || [ "$i" -eq "$n" ]; then
    echo "progress q=$q $i/$n shards"
  fi
done

# aggregate all shard logs into one exact DONE summary and log manifest
python3 - "$outdir" "$q" "$HERE/work/$tag/search_$(basename "${base%.txt}" | sed "s/^rows_//").out" <<'PY'
import re,sys,hashlib,os,glob
outdir,q,outp=sys.argv[1],int(sys.argv[2]),sys.argv[3]
files=sorted(glob.glob(os.path.join(outdir,'s_*.out')))
tot=[0,0,0,0,0]; extra=[]
for p in files:
    lines=[l.rstrip('\n') for l in open(p)]
    d=[l for l in lines if l.startswith('DONE ')]
    assert len(d)==1, p
    m=re.match(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+)',d[0])
    assert m, d[0]
    vals=list(map(int,m.groups()))
    assert vals[0]==q
    for k in range(5): tot[k]+=vals[k+1]
    for l in lines:
        if not l.startswith('DONE '): extra.append(l)
with open(outp,'w') as f:
    for l in extra: f.write(l+'\n')
    f.write(f'DONE q={q} rows={tot[0]} nodes={tot[1]} leaves={tot[2]} valid={tot[3]} found={tot[4]} time=sharded\n')
print(f'AGGREGATE q={q} shards={len(files)} rows={tot[0]} nodes={tot[1]} leaves={tot[2]} valid={tot[3]} found={tot[4]}')
PY

( cd "$outdir" && sha256sum s_*.out > SHA256SUMS_logs )

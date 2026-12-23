#!/usr/bin/env bash
# Regenerate the (q,m)=(10,37) 139,661,324-row necessary-condition list using
# the audited D9 gen_rows_stream binary and split it deterministically into
# 280 shards of 500,000 rows (last 161,324).  Verifies exact per-shard SHA-256
# against the prior manifest/meta, global SHA-256 670ebbe5..., bytes
# 8,623,036,506, and rows 139,661,324.  Places relative symlinks in the prior
# beyond-8 shard directory so the unmodified D9 verifier/search read them in
# place; prior SHA256SUMS/.gen_done are never modified.
set -euo pipefail
HERE="$(cd "$(dirname "$0")/.." && pwd)"
REPO="$(cd "$HERE/../../.." && pwd)"
D9="$REPO/research/topheavy-beyond-9/D9"
PREV8="$REPO/research/topheavy-beyond-8/D10_m37_q10"
BIN="$D9/bin/gen_rows_stream"
BIN_SHA=e85f5562d5a4247d0c5fec70f9b893b7068dfb905e4160b6eb336e68bb6af0e8
MDIR="$HERE/work/m37"
SH="$MDIR/shards_rows_q10_m37"
PREVSH="$PREV8/work/m37/shards_rows_q10_m37"
PIPE="$MDIR/.rows_q10_m37.pipe"
OUTLOG="$HERE/logs/regenerate_stream_shards.log"
GENOUT="$MDIR/gen_rows_q10_m37.out"
mkdir -p "$MDIR" "$SH" "$HERE/logs"
got=$(sha256sum "$BIN" | awk '{print $1}')
[ "$got" = "$BIN_SHA" ] || { echo "gen_rows_stream SHA mismatch: $got" >&2; exit 1; }
[ "$(sha256sum "$PREVSH/SHA256SUMS" | awk '{print $1}')" = "40ffcd29ba0c32c2c1a82839074959b7620975ccda39f2928e464457f8f765ac" ] || { echo "prior shard manifest SHA mismatch" >&2; exit 1; }
rm -f "$SH"/s_*.txt "$PIPE"
mkfifo "$PIPE"
split -l 500000 -d -a 4 --additional-suffix=.txt "$PIPE" "$SH/s_" &
SPLIT_PID=$!
t0=$(date +%s)
"$BIN" 10 37 30 "$PIPE" > "$GENOUT" &
GEN_PID=$!
set +e
wait "$GEN_PID"; GEN_RC=$?
wait "$SPLIT_PID"; SPLIT_RC=$?
set -e
rm -f "$PIPE"
t1=$(date +%s)
[ "$GEN_RC" -eq 0 ] && [ "$SPLIT_RC" -eq 0 ] || { echo "generation failed: gen_rc=$GEN_RC split_rc=$SPLIT_RC" >&2; exit 1; }
cat "$GENOUT"
python3 - "$SH" "$PREVSH/SHA256SUMS" "$PREV8/work/m37/rows_q10_m37.meta.txt" "$MDIR/rows_q10_m37.regenerated.meta.txt" "$MDIR/rows_q10_m37.regenerated_summary.txt" <<'PY'
import glob, hashlib, os, sys
sh, prior_man_path, prior_meta_path, out_meta, out_summary = sys.argv[1:6]
NSH = 280; CHUNK = 500000; ROWS = 139661324; BYTES = 8623036506
ROW_SHA = '670ebbe5cda29d6e4aa3e2101bc2c0318b14e44ee817466826b652caf1b24a20'
prior_man = {}
for ln in open(prior_man_path):
    h, n = ln.split(); prior_man[n] = h
assert len(prior_man) == NSH
meta_lines = open(prior_meta_path).read().splitlines()
meta_by = {}
for ln in meta_lines[7:]:
    name, sz, nr, h = ln.split()
    meta_by[name] = (int(sz), int(nr), h)
assert len(meta_by) == NSH
files = sorted(glob.glob(os.path.join(sh, 's_*.txt')))
assert [os.path.basename(f) for f in files] == [f's_{i:04d}.txt' for i in range(NSH)], len(files)
g = hashlib.sha256(); tot_lines = tot_bytes = bad = 0
rows_meta = []
man_bytes = []
for i, f in enumerate(files):
    name = f's_{i:04d}.txt'
    h = hashlib.sha256(); ln_ct = 0; sz = 0
    with open(f, 'rb') as fh:
        while True:
            b = fh.read(1 << 20)
            if not b: break
            h.update(b); g.update(b); sz += len(b); ln_ct += b.count(b'\n')
    hh = h.hexdigest()
    exp_rows = CHUNK if i < NSH - 1 else ROWS - (NSH - 1) * CHUNK
    psz, pnr, ph = meta_by[name]
    if not (ln_ct == exp_rows == pnr and sz == psz and hh == ph == prior_man[name]):
        bad += 1
        print('BAD', name, ln_ct, exp_rows, sz, psz, hh, ph, prior_man[name], file=sys.stderr)
    tot_lines += ln_ct; tot_bytes += sz
    rows_meta.append(f'{name} {sz} {ln_ct} {hh}\n')
    man_bytes.append(f'{hh}  {name}\n')
assert bad == 0, f'bad shards: {bad}'
assert tot_lines == ROWS, tot_lines
assert tot_bytes == BYTES, tot_bytes
assert g.hexdigest() == ROW_SHA, g.hexdigest()
with open(os.path.join(sh, 'SHA256SUMS'), 'w') as f:
    f.writelines(man_bytes)
assert hashlib.sha256(open(os.path.join(sh, 'SHA256SUMS'), 'rb').read()).hexdigest() == \
    '40ffcd29ba0c32c2c1a82839074959b7620975ccda39f2928e464457f8f765ac'
with open(out_meta, 'w') as f:
    f.write('q=10 m=37 minL=30\n')
    f.write(f'rows={tot_lines}\nbytes={tot_bytes}\nsha256={g.hexdigest()}\n')
    f.write(f'shards={NSH}\nchunk={CHUNK}\nlast_shard_rows={ROWS - (NSH - 1) * CHUNK}\n')
    f.writelines(rows_meta)
with open(out_summary, 'w') as f:
    f.write(f'REGENERATED rows={tot_lines} bytes={tot_bytes} shards={NSH} sha256={g.hexdigest()} bad={bad}\n')
    f.write('PER_SHARD_SHA_MATCH_PRIOR_MANIFEST=1\n')
    f.write('PER_SHARD_META_ROW_SIZE_MATCH=1\n')
    f.write('PRIOR_MANIFEST_SHA256=40ffcd29ba0c32c2c1a82839074959b7620975ccda39f2928e464457f8f765ac\n')
print(f'REGENERATED rows={tot_lines} bytes={tot_bytes} shards={NSH} sha256={g.hexdigest()} bad={bad}')
PY
# place symlinks in prior read-only shard directory (do not touch SHA256SUMS/.gen_done)
for i in $(seq 0 279); do
  name=$(printf 's_%04d.txt' "$i")
  if [ ! -e "$PREVSH/$name" ] && [ ! -L "$PREVSH/$name" ]; then
    ln -s "$SH/$name" "$PREVSH/$name"
  fi
done
nlinks=$(ls -l "$PREVSH"/s_*.txt | wc -l)
t2=$(date +%s)
{
  echo "gen_wall_s=$((t1-t0)) total_wall_s=$((t2-t0))"
  echo "gen_out=$(cat "$GENOUT")"
  echo "shards_symlinked=$nlinks"
  echo "regenerated_summary=$(cat "$MDIR/rows_q10_m37.regenerated_summary.txt")"
} | tee "$OUTLOG"
echo "REGEN_STREAM_SHARDS_DONE" | tee -a "$OUTLOG"

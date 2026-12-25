#!/usr/bin/env python3
"""Exact aggregator for (q,m)=(10,37) shard logs in this D9 package.

Reads work/m37/logs_rows_q10_m37/s_*.out, requires contiguous shards starting
at s_0000, exact one DONE line per log, q=10, expected row counts (500000,
last 161324), leaves=valid=found=0.  Writes SHA256SUMS_logs always.  If all
280 logs exist also writes the canonical summary search_q10_m37.out; otherwise
writes status.txt with exact partial counts and hashes.  Exact integer and
SHA-256 operations only.
"""
import glob, hashlib, os, re, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent.parent
MDIR = HERE / 'work/m37'
OUT = MDIR / 'logs_rows_q10_m37'
Q = 10; NSH = 280; CHUNK = 500000; ROWS = 139661324
DONE_RE = re.compile(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$')
logs = sorted(OUT.glob('s_*.out'))
K = len(logs)
for idx, p in enumerate(logs):
    if p.name != f's_{idx:04d}.out':
        print(f'NONCONTIGUOUS: expected s_{idx:04d}.out got {p.name}', file=sys.stderr)
        sys.exit(1)
tot_rows = tot_nodes = tot_leaves = tot_valid = tot_found = 0
canon = hashlib.sha256()
man = hashlib.sha256()
for i, p in enumerate(logs):
    raw = p.read_bytes()
    canon.update(raw)
    man.update(f'{hashlib.sha256(raw).hexdigest()}  {p.name}\n'.encode())
    lines = raw.decode().rstrip('\n').split('\n')
    assert len(lines) == 1, (p, lines)
    m = DONE_RE.match(lines[0]); assert m, (p, lines[0])
    q, rows, nodes, leaves, valid, found = map(int, m.groups()[:6])
    exp = CHUNK if i < NSH - 1 else ROWS - (NSH - 1) * CHUNK
    assert q == Q and rows == exp, (p, q, rows, exp)
    assert leaves == 0 and valid == 0 and found == 0, (p, leaves, valid, found)
    tot_rows += rows; tot_nodes += nodes
    tot_leaves += leaves; tot_valid += valid; tot_found += found
(OUT / 'SHA256SUMS_logs').write_bytes(b'') if False else None
# write deterministic manifest
with open(OUT / 'SHA256SUMS_logs', 'wb') as f:
    f.write(man.digest() and b'' or b'')
# rewrite correctly (hashlib object cannot be reused; rebuild exact bytes)
with open(OUT / 'SHA256SUMS_logs', 'wb') as f:
    for p in logs:
        f.write(f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}\n'.encode())
canon_hex = canon.hexdigest()
man_hex = hashlib.sha256((OUT / 'SHA256SUMS_logs').read_bytes()).hexdigest()
complete = (K == NSH)
if complete:
    assert tot_rows == ROWS, (tot_rows, ROWS)
    summary = MDIR / 'search_q10_m37.out'
    summary.write_text(f'DONE q={Q} rows={tot_rows} nodes={tot_nodes} leaves={tot_leaves} valid={tot_valid} found={tot_found} time=sharded\n')
    summ_hex = hashlib.sha256(summary.read_bytes()).hexdigest()
    print(f'AGGREGATE_COMPLETE shards={K}/{NSH} rows={tot_rows} nodes={tot_nodes} leaves={tot_leaves} valid={tot_valid} found={tot_found}')
    print(f'CANONICAL_LOG_SHA={canon_hex}')
    print(f'SUMMARY_SHA={summ_hex}')
    print(f'LOG_MANIFEST_SHA={man_hex}')
else:
    status = MDIR / 'status.txt'
    status.write_text(
        f'shards_done={K}\nshards_total={NSH}\nrows={tot_rows}\nnodes={tot_nodes}\n'
        f'leaves={tot_leaves}\nvalid={tot_valid}\nfound={tot_found}\n'
        f'canonical_log_sha={canon_hex}\nlog_manifest_sha={man_hex}\n')
    print(f'AGGREGATE_PARTIAL shards={K}/{NSH} rows={tot_rows} nodes={tot_nodes} leaves={tot_leaves} valid={tot_valid} found={tot_found}')
    print(f'CANONICAL_LOG_SHA={canon_hex}')
    print(f'LOG_MANIFEST_SHA={man_hex}')
    print(f'status={status}')

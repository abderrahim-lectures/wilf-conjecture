#!/usr/bin/env python3
"""Exact aggregator for (q,m)=(10,38) search logs.  Canonical partial state:
largest contiguous prefix s_0000..s_{K-1} of valid DONE logs; sums rows/nodes,
computes canonical concatenated-log SHA-256 and log manifest SHA-256.
Exact integers/SHA-256 only."""
import hashlib, re, sys
from pathlib import Path
D = Path(__file__).resolve().parent.parent
LOGS = D / 'work/m38/logs_rows_q10_m38'
MDIR = D / 'work/m38'
Q=10; NSH=390; CHUNK=500000; ROWS=194586675; LAST=86675
DONE_RE = re.compile(r'^DONE q=(\d+) rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$')
def expected_rows(i): return CHUNK if i < NSH - 1 else LAST
logs = sorted(LOGS.glob('s_*.out'))
present = {}
for p in logs:
    m_idx = re.match(r'^s_(\d{4})\.out$', p.name)
    if not m_idx: raise AssertionError(f'bad log name {p.name}')
    present[int(m_idx.group(1))] = p
# canonical contiguous prefix
K = 0
while K in present:
    K += 1
tot_rows = tot_nodes = 0
canon = hashlib.sha256()
man_lines = []
for i in range(K):
    p = present[i]
    raw = p.read_bytes()
    canon.update(raw)
    man_lines.append(f'{hashlib.sha256(raw).hexdigest()}  {p.name}\n')
    lines = raw.decode().rstrip('\n').split('\n')
    if len(lines) != 1: raise AssertionError(f'{p}: lines')
    m = DONE_RE.match(lines[0])
    if not m: raise AssertionError(f'{p}: bad DONE')
    q, rows, nodes, leaves, valid, found = map(int, m.groups()[:6])
    if q != Q or rows != expected_rows(i) or leaves or valid or found:
        raise AssertionError(f'{p}: content mismatch')
    tot_rows += rows; tot_nodes += nodes
canon_hex = canon.hexdigest()
man_bytes = ''.join(man_lines).encode()
(LOGS / 'SHA256SUMS_logs').write_bytes(man_bytes)
man_hex = hashlib.sha256(man_bytes).hexdigest()
extra = sorted(i for i in present if i >= K)
complete = (K == NSH)
status = (f'shards_done={K}\nshards_total={NSH}\nrows={tot_rows}\nnodes={tot_nodes}\n'
          f'leaves=0\nvalid=0\nfound=0\n'
          f'canonical_log_sha={canon_hex}\nlog_manifest_sha={man_hex}\n'
          f'residual_shards={NSH-K}\nresidual_rows={ROWS-tot_rows}\n'
          f'extra_nonprefix_logs={len(extra)}\n')
if complete:
    summary = MDIR / 'search_q10_m38.out'
    summary.write_text(f'DONE q={Q} rows={tot_rows} nodes={tot_nodes} leaves=0 valid=0 found=0 time=sharded\n')
    status += f'summary_sha={hashlib.sha256(summary.read_bytes()).hexdigest()}\n'
(MDIR / 'status.txt').write_text(status)
print(f'AGGREGATE_{"COMPLETE" if complete else "PARTIAL"} shards={K}/{NSH} rows={tot_rows} nodes={tot_nodes} leaves=0 valid=0 found=0 canonical_sha={canon_hex} residual_shards={NSH-K} residual_rows={ROWS-tot_rows} extra_nonprefix={len(extra)}')
if extra: print('EXTRA_NONPREFIX', extra[:20], '...' if len(extra)>20 else '')

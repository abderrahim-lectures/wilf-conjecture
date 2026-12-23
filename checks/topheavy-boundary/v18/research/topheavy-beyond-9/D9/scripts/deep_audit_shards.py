#!/usr/bin/env python3
"""Exact live deep audit of the 280 prior row shards for D9 (q,m)=(10,37).

Reads every shard in the read-only prior package
research/topheavy-beyond-8/D10_m37_q10/work/m37/shards_rows_q10_m37,
verifies each SHA-256 against SHA256SUMS, accumulates the concatenated
SHA-256, bytes and line count, and asserts exact total 139,661,324 lines,
8,623,036,506 bytes, SHA-256 670ebbe5... .  If the prior shard files are
absent (they were externally deleted at ~06:13 UTC on 2026-12-23, after this
audit completed), the saved output log logs/deep_shard_audit.out is evidence
of the earlier live run; its SHA-256 is checked by verify.py.
"""
import hashlib, os, sys, time
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
SH = os.path.join(REPO, 'research/topheavy-beyond-8/D10_m37_q10/work/m37/shards_rows_q10_m37')
ROWS = 139661324; BYTES = 8623036506
ROW_SHA = '670ebbe5cda29d6e4aa3e2101bc2c0318b14e44ee817466826b652caf1b24a20'
man = {}
for ln in open(os.path.join(SH, 'SHA256SUMS')):
    h, n = ln.split(); man[n] = h
assert len(man) == 280
t0 = time.time(); ch = hashlib.sha256(); total_lines = total_bytes = bad = 0
for i in range(280):
    n = f's_{i:04d}.txt'; p = os.path.join(SH, n)
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        while True:
            b = f.read(1 << 20)
            if not b: break
            h.update(b); ch.update(b); total_bytes += len(b); total_lines += b.count(b'\n')
    if h.hexdigest() != man[n]:
        bad += 1; print('BAD', n, flush=True)
dt = time.time() - t0
print('bad', bad, 'bytes', total_bytes, 'lines', total_lines, 'concat_sha', ch.hexdigest(), 'wall_s', round(dt, 3))
assert bad == 0 and total_lines == ROWS and total_bytes == BYTES and ch.hexdigest() == ROW_SHA
print('DEEP_AUDIT_PASS')

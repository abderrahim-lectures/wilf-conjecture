#!/usr/bin/env python3
"""Exact manifest/meta builder for the 390 canonical row shards (q=10,m=38).
Reads every shard once; exact integer/SHA-256 only."""
import hashlib, sys
from pathlib import Path
D = Path(__file__).resolve().parent.parent
SH = D / 'work/m38/shards_rows_q10_m38'
NSH = 390; CHUNK = 500000
total_rows = total_bytes = 0
gh = hashlib.sha256()
meta_lines = []
man_lines = []
for i in range(NSH):
    name = f's_{i:04d}.txt'
    p = SH / name
    if not p.exists():
        sys.exit(f'missing {p}')
    h = hashlib.sha256(); sz = 0; lines = 0
    with open(p, 'rb') as f:
        while True:
            b = f.read(1 << 20)
            if not b: break
            h.update(b); gh.update(b); sz += len(b); lines += b.count(b'\n')
    exp = CHUNK if i < NSH - 1 else 86675
    if lines != exp:
        sys.exit(f'row mismatch {name}: {lines}!={exp}')
    hx = h.hexdigest()
    man_lines.append(f'{hx}  {name}\n')
    meta_lines.append(f'{name} {sz} {lines} {hx}\n')
    total_rows += lines; total_bytes += sz
    if i % 50 == 0 or i == NSH - 1:
        print(f'shard {i} rows_cum={total_rows} bytes_cum={total_bytes}', flush=True)
if total_rows != 194586675:
    sys.exit(f'total rows {total_rows}!=194586675')
(SH / 'SHA256SUMS').write_text(''.join(man_lines))
head = ['q=10 m=38 minL=30', f'rows={total_rows}', f'bytes={total_bytes}',
        f'sha256={gh.hexdigest()}', f'shards={NSH}', f'chunk={CHUNK}',
        f'last_shard_rows={86675}']
(D / 'work/m38/rows_q10_m38.meta.txt').write_text('\n'.join(head + [l.rstrip('\n') for l in meta_lines]) + '\n')
print('total_rows', total_rows, 'total_bytes', total_bytes, 'sha256', gh.hexdigest())
print('MANIFEST_META_DONE')

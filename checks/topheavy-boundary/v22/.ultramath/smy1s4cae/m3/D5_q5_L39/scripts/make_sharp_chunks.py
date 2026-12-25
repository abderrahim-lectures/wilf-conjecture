#!/usr/bin/env python3
"""Deterministically split the LP-survivor row file sigs_q5_L39_lp_surv.txt
into 8 balanced sharp-stage chunks (cells/q5_L39/sharp_chunks/chunk_XX.txt)
and write chunks_manifest.txt with exact SHA-256 hashes."""
import hashlib, os, sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
CELL = os.path.join(ROOT, 'cells', 'q5_L39')
SCH = os.path.join(CELL, 'sharp_chunks')
NCH = int(sys.argv[1]) if len(sys.argv) > 1 else 8
os.makedirs(SCH, exist_ok=True)


def sha(b):
    return hashlib.sha256(b).hexdigest()


rows = open(os.path.join(CELL, 'sigs_q5_L39_lp_surv.txt')).readlines()
assert all(l.strip() for l in rows)
base = len(rows) // NCH
rem = len(rows) % NCH
pos = 0
man = []
for c in range(NCH):
    cnt = base + (1 if c < rem else 0)
    chunk = rows[pos:pos + cnt]
    p = os.path.join(SCH, f'chunk_{c:02d}.txt')
    with open(p, 'w') as f:
        f.writelines(chunk)
    man.append(f'{c} start={pos} end={pos+cnt} rows={cnt} sha256={sha(open(p,"rb").read())}')
    pos += cnt
assert pos == len(rows)
with open(os.path.join(SCH, 'chunks_manifest.txt'), 'w') as f:
    f.write('\n'.join(man) + '\n')
print(f'sharp chunks={NCH} rows={len(rows)} first_rows={base + (1 if rem else 0)} last_rows={base}')

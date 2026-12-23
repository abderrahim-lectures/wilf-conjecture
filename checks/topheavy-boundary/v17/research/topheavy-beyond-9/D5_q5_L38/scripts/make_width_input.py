#!/usr/bin/env python3
"""Build the width-LP input for q=5,L=38 from the sharp stage and split it
into deterministic resumable chunks.

Input rows of width_lp.py:
  * sharp-feasible rows of completed chunks c00..c05 (exact sharp certs cover
    the remaining rows of those chunks), followed by
  * all rows of chunks c06 and c07 (sharp stage of D2_q5_L38 was incomplete,
    so those rows are passed directly to the stronger width LP; every width
    certificate is valid for the width model which contains the sharp model).
"""
import hashlib, os, sys
ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
CELL = os.path.join(ROOT, 'cells', 'q5_L38')
SC = os.path.join(CELL, 'sharp_chunks')
NCH = int(sys.argv[1]) if len(sys.argv) > 1 else 20

def sha(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

rows = []
for c in range(6):
    p = os.path.join(SC, f'q5_L38_c{c:02d}_sharp_feasible.txt')
    rows.extend(open(p).readlines())
n_sharp = len(rows)
for c in (6, 7):
    p = os.path.join(SC, f'chunk_{c:02d}.txt')
    rows.extend(open(p).readlines())
n_bypass = len(rows) - n_sharp
# sanity: no duplicate rows
assert len(set(rows)) == len(rows), 'duplicate rows in width input'
merged = os.path.join(CELL, 'sharp_feasible_q5_L38.txt')
with open(merged, 'w') as f:
    f.writelines(rows)
# Save exactly the bypassed rows separately for audit.
bypass = os.path.join(CELL, 'sharp_bypass_c06_c07_q5_L38.txt')
with open(bypass, 'w') as f:
    f.writelines(rows[n_sharp:])
print(f'sharp_feasible_from_c00_c05={n_sharp} bypass_c06_c07={n_bypass} '
      f'total={len(rows)} sha256={sha(merged)}')

# Deterministic balanced chunks
W = os.path.join(CELL, 'width_chunks')
os.makedirs(W, exist_ok=True)
base = len(rows) // NCH
rem = len(rows) % NCH
pos = 0
man = []
for c in range(NCH):
    cnt = base + (1 if c < rem else 0)
    cd = os.path.join(W, f'c{c:02d}')
    os.makedirs(cd, exist_ok=True)
    chunk = rows[pos:pos + cnt]
    p = os.path.join(cd, 'sharp_feasible_q5_L38.txt')
    with open(p, 'w') as f:
        f.writelines(chunk)
    h = sha(p)
    man.append(f'c{c:02d} start={pos} end={pos+cnt} rows={cnt} sha256={h}')
    pos += cnt
    open(os.path.join(cd, 'rows.sha256'), 'w').write(h + '  sharp_feasible_q5_L38.txt\n')
with open(os.path.join(W, 'chunks_manifest.txt'), 'w') as f:
    f.write('\n'.join(man) + '\n')
print(f'width chunks={NCH} first_rows={base + (1 if rem else 0)} last_rows={base}')

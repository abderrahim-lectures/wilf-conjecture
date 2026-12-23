#!/usr/bin/env python3
"""Merge all chunked search_v7 outputs into canonical per-row lines and a
global search log; verify chunk coverage and exact totals.  Exact integer
arithmetic only."""
import hashlib, os, re, sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
CELL = os.path.join(ROOT, 'cells', 'q5_L38')
CH = os.path.join(CELL, 'search_chunks')

def sha256(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

def main():
    manifest = {}
    for ln in open(os.path.join(CH, 'chunks_manifest.txt')):
        tok = ln.split()
        i = int(tok[0])
        vals = dict(x.split('=') for x in tok[1:])
        manifest[i] = (int(vals['start']), int(vals['end']),
                       int(vals['rows']), vals['sha256'])
    nch = len(manifest)
    all_rows = []
    for i in range(nch):
        p = os.path.join(CH, f'chunk_{i:03d}.txt')
        assert sha256(p) == manifest[i][3], ('chunk sha', i)
        all_rows.extend(open(p).readlines())
    full_rows = open(os.path.join(CELL, 'width_feasible_q5_L38.txt')).readlines()
    assert all_rows == full_rows
    nrows = len(full_rows)

    row_re = re.compile(r'^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) t=([0-9.]+)$')
    done_re = re.compile(r'^DONE q=5 rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$')
    canonical = []
    log_lines = []
    total_nodes = total_leaves = total_valid = total_found = 0
    chunk_stats = []
    for i in range(nch):
        st, en, nr, h = manifest[i]
        out = os.path.join(CH, f'chunk_{i:03d}.out')
        seen = 0
        cn = cl = cv = cf = 0
        done = None
        for line in open(out):
            line = line.strip()
            mm = row_re.match(line)
            if mm:
                local = int(mm.group(1)); nn = int(mm.group(2))
                ll = int(mm.group(3)); vv = int(mm.group(4)); ff = int(mm.group(5))
                assert local == seen, (i, local, seen)
                seen += 1
                cn += nn; cl += ll; cv += vv; cf += ff
                gidx = st + local
                canonical.append(f'{gidx} {nn} {ll} {vv} {ff}\n')
                log_lines.append(f'ROW {gidx} nodes={nn} leaves={ll} valid={vv} found={ff} t={mm.group(6)}\n')
                continue
            md = done_re.match(line)
            if md:
                done = tuple(int(md.group(j)) for j in range(1, 6))
        assert seen == nr, (i, seen, nr)
        assert done == (nr, cn, cl, cv, cf), (i, done, nr, cn, cl, cv, cf)
        total_nodes += cn; total_leaves += cl; total_valid += cv; total_found += cf
        chunk_stats.append((i, nr, cn, cl, cv, cf))
    assert len(canonical) == nrows
    cpath = os.path.join(CELL, 'search_v7_canonical.txt')
    with open(cpath, 'w') as f:
        f.writelines(canonical)
    lpath = os.path.join(CELL, 'search_v7_all.out')
    with open(lpath, 'w') as f:
        f.writelines(log_lines)
        f.write(f'DONE q=5 rows={nrows} nodes={total_nodes} leaves={total_leaves} valid={total_valid} found={total_found} time=merged\n')
    with open(os.path.join(CELL, 'search_chunk_stats.txt'), 'w') as f:
        for s in chunk_stats:
            f.write(f'chunk={s[0]:03d} rows={s[1]} nodes={s[2]} leaves={s[3]} valid={s[4]} found={s[5]}\n')
        f.write(f'TOTAL rows={nrows} nodes={total_nodes} leaves={total_leaves} valid={total_valid} found={total_found}\n')
    print(f'MERGED rows={nrows} nodes={total_nodes} leaves={total_leaves} valid={total_valid} found={total_found}')
    print(f'canonical_sha256={sha256(cpath)}')
    print(f'log_sha256={sha256(lpath)}')
    return 0

if __name__ == '__main__':
    sys.exit(main())

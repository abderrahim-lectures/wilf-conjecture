#!/usr/bin/env python3
"""Update generated search stats/residual files for D5 (5,38) after all 929
deterministic chunks completed with DONE lines. Exact integer parsing only.
Writes:
  cells/q5_L38/search_partial_stats.txt  (same line format, all 929 chunks)
  cells/q5_L38/search_residual_chunks.txt (empty: zero residual chunks)
Does not touch any certificate or chunk input/output file.
"""
import os, re, sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
REPO = os.path.abspath(os.path.join(ROOT, '..', '..', '..'))
PKG = os.path.join(REPO, 'research', 'topheavy-beyond-9', 'D5_q5_L38')
CELL = os.path.join(PKG, 'cells', 'q5_L38')
CH = os.path.join(CELL, 'search_chunks')
ROW_RE = re.compile(r'^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) t=([0-9.]+)$')
DONE_RE = re.compile(r'^DONE q=5 rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$')

def main():
    manifest = {}
    for ln in open(os.path.join(CH, 'chunks_manifest.txt')):
        tok = ln.split(); i = int(tok[0]); v = dict(x.split('=') for x in tok[1:])
        manifest[i] = (int(v['rows']),)
    nch = len(manifest)
    assert sorted(manifest) == list(range(nch))
    stats = []
    total_rows = total_nodes = total_leaves = total_valid = total_found = 0
    residual = []
    for i in range(nch):
        nr = manifest[i][0]
        p = os.path.join(CH, f'chunk_{i:03d}.out')
        if not os.path.exists(p):
            residual.append(i); continue
        seen = 0; done = None
        cn = cl = cv = cf = 0
        for raw in open(p):
            line = raw.strip()
            m = ROW_RE.match(line)
            if m:
                assert int(m.group(1)) == seen
                seen += 1
                cn += int(m.group(2)); cl += int(m.group(3)); cv += int(m.group(4)); cf += int(m.group(5))
                continue
            d = DONE_RE.match(line)
            if d:
                assert done is None
                done = (int(d.group(1)), int(d.group(2)), int(d.group(3)), int(d.group(4)), int(d.group(5)), d.group(6))
        assert done is not None and seen == nr
        assert done[:5] == (nr, cn, cl, cv, cf), (i, done, nr, cn, cl, cv, cf)
        assert cl == 0 and cv == 0 and cf == 0
        stats.append((i, nr, cn, cl, cv, cf, done[5]))
        total_rows += nr; total_nodes += cn; total_leaves += cl; total_valid += cv; total_found += cf
    assert not residual, residual
    with open(os.path.join(CELL, 'search_partial_stats.txt'), 'w') as f:
        for i, nr, cn, cl, cv, cf, tt in stats:
            f.write(f'chunk={i:03d} rows={nr} nodes={cn} leaves={cl} valid={cv} found={cf} t={tt}\n')
        f.write(f'TOTAL chunks={nch} rows={total_rows} nodes={total_nodes} leaves={total_leaves} valid={total_valid} found={total_found}\n')
    open(os.path.join(CELL, 'search_residual_chunks.txt'), 'w').close()
    print(f'UPDATED_SEARCH_STATS chunks={nch} rows={total_rows} nodes={total_nodes} leaves={total_leaves} valid={total_valid} found={total_found} residual_chunks=0')
    return 0

if __name__ == '__main__':
    sys.exit(main())

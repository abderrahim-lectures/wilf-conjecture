#!/usr/bin/env python3
"""Exact integer-only audit of D5 (q,|L|)=(5,38) search chunk outputs.

Verifies the SHA-256 of every chunk input against chunks_manifest.txt, then
parses every completed chunk_XXX.out (ROW lines + DONE line), checking:
  * ROW indices are exactly 0..rows-1 in order,
  * DONE rows/nodes/leaves/valid/found equal the exact sums of the ROW lines,
  * no unexpected nonempty lines,
  * global totals and residual chunk/row counts are exact integers.
Never uses floating point; timing strings are only checked by regex.
"""
import hashlib, json, os, re, sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
REPO = os.path.abspath(os.path.join(ROOT, '..', '..', '..'))
PKG = os.path.join(REPO, 'research', 'topheavy-beyond-9', 'D5_q5_L38')
CELL = os.path.join(PKG, 'cells', 'q5_L38')
CH = os.path.join(CELL, 'search_chunks')

ROW_RE = re.compile(r'^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) t=([0-9.]+)$')
DONE_RE = re.compile(r'^DONE q=5 rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$')

def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

def main():
    lo = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    hi = int(sys.argv[2]) if len(sys.argv) > 2 else 928
    write_json = '--json' in sys.argv
    manifest = {}
    for ln in open(os.path.join(CH, 'chunks_manifest.txt')):
        tok = ln.split()
        i = int(tok[0])
        vals = dict(x.split('=') for x in tok[1:])
        manifest[i] = (int(vals['start']), int(vals['end']),
                       int(vals['rows']), vals['sha256'])
    nch = len(manifest)
    assert sorted(manifest) == list(range(nch))
    # Verify every chunk input file against its manifest hash.
    allrows = []
    for i in range(nch):
        p = os.path.join(CH, f'chunk_{i:03d}.txt')
        assert os.path.exists(p), ('missing chunk input', i)
        assert sha256_file(p) == manifest[i][3], ('chunk input sha mismatch', i)
        allrows.extend(open(p).readlines())
    full = open(os.path.join(CELL, 'width_feasible_q5_L38.txt')).readlines()
    assert allrows == full, 'chunk inputs do not concatenate to width_feasible'
    # Optional full-file SHA check.
    assert sha256_file(os.path.join(CELL, 'width_feasible_q5_L38.txt')) == \
        'a72ee2b5e316a59b6cf7658f06430523c7ad4e8ce911d863b019ec54840668e6'

    done = []
    residual = []
    total_rows = total_nodes = total_leaves = total_valid = total_found = 0
    range_rows = range_nodes = 0
    range_done = []
    for i in range(nch):
        st, en, nr, h = manifest[i]
        out = os.path.join(CH, f'chunk_{i:03d}.out')
        if not os.path.exists(out):
            residual.append(i); continue
        seen = 0
        cn = cl = cv = cf = 0
        done_rec = None
        bad = False
        for raw in open(out):
            line = raw.strip()
            if not line:
                continue
            mm = ROW_RE.match(line)
            if mm:
                local = int(mm.group(1))
                if local != seen:
                    bad = True
                seen += 1
                nn, ll, vv, ff = (int(mm.group(j)) for j in range(2, 6))
                cn += nn; cl += ll; cv += vv; cf += ff
                continue
            md = DONE_RE.match(line)
            if md:
                assert done_rec is None, ('multiple DONE lines', i)
                done_rec = tuple(int(md.group(j)) for j in range(1, 6))
                continue
            bad = True
        if bad or done_rec is None or seen != nr or done_rec != (nr, cn, cl, cv, cf):
            residual.append(i)
            continue
        done.append(i)
        total_rows += nr; total_nodes += cn; total_leaves += cl; total_valid += cv; total_found += cf
        if lo <= i <= hi:
            range_done.append(i)
            range_rows += nr; range_nodes += cn
    out = {
        'chunks_total': nch,
        'chunks_done': len(done),
        'rows_done': total_rows,
        'nodes_done': total_nodes,
        'leaves_done': total_leaves,
        'valid_done': total_valid,
        'found_done': total_found,
        'residual_chunks': len(residual),
        'residual_rows': sum(manifest[i][2] for i in residual),
        'range_lo': lo,
        'range_hi': hi,
        'range_chunks_done': len(range_done),
        'range_chunks_total': hi - lo + 1,
        'range_rows_done': range_rows,
        'range_nodes_done': range_nodes,
        'done_chunks': done,
        'residual_chunks_list': residual,
        'range_done_chunks': range_done,
    }
    print('CHUNK_AUDIT_INPUTS_OK chunks=%d input_rows=%d input_sha=a72ee2b5e316a59b6cf7658f06430523c7ad4e8ce911d863b019ec54840668e6' % (nch, len(full)))
    print('CHUNK_AUDIT done=%d/%d rows=%d nodes=%d leaves=%d valid=%d found=%d residual_chunks=%d residual_rows=%d' % (
        len(done), nch, total_rows, total_nodes, total_leaves, total_valid, total_found,
        len(residual), out['residual_rows']))
    print('RANGE_AUDIT lo=%d hi=%d done=%d/%d rows=%d nodes=%d' % (
        lo, hi, len(range_done), hi - lo + 1, range_rows, range_nodes))
    if write_json:
        jp = os.path.join(ROOT, 'status', 'chunk_progress_%03d_%03d.json' % (lo, hi))
        with open(jp, 'w') as f:
            json.dump(out, f, indent=1, sort_keys=True)
            f.write('\n')
        print('WROTE', jp)
    return 0

if __name__ == '__main__':
    sys.exit(main())

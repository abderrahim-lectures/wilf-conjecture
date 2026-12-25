#!/usr/bin/env python3
"""Merge chunked search_v7 outputs for cell (q,|L|)=(5,39).

Works for a partial or complete state.  Exact integer arithmetic only.
For every completed chunk (output ending with a DONE line):
  * verifies ROW line indices are 0..nr-1, the DONE totals equal the sum of
    the ROW lines, and leaves=valid=found=0;
  * appends canonical global lines 'gidx nodes leaves valid found'.
Writes:
  cells/q5_L39/search_partial_canonical.txt  (completed rows, canonical order)
  cells/q5_L39/search_chunk_stats.txt
  cells/q5_L39/search_residual_chunks.txt
  cells/q5_L39/search_partial_summary.json
and, if all chunks are complete, also
  cells/q5_L39/search_v7_canonical.txt and cells/q5_L39/search_v7_all.out.
"""
import hashlib, json, os, re, sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
CELL = os.path.join(ROOT, 'cells', 'q5_L39')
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
    assert sorted(manifest) == list(range(nch))
    all_rows = []
    for i in range(nch):
        p = os.path.join(CH, f'chunk_{i:04d}.txt')
        assert sha256(p) == manifest[i][3], ('chunk sha', i)
        all_rows.extend(open(p).readlines())
    full_rows = open(os.path.join(CELL, 'width_feasible_q5_L39.txt')).readlines()
    assert all_rows == full_rows
    nrows = len(full_rows)

    row_re = re.compile(r'^ROW (\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) t=([0-9.]+)$')
    done_re = re.compile(r'^DONE q=5 rows=(\d+) nodes=(\d+) leaves=(\d+) valid=(\d+) found=(\d+) time=([0-9.]+)s$')
    canonical = []
    log_lines = []
    total_nodes = total_leaves = total_valid = total_found = 0
    total_rows = 0
    chunk_stats = []
    residual = []
    residual_rows = 0
    for i in range(nch):
        st, en, nr, h = manifest[i]
        out = os.path.join(CH, f'chunk_{i:04d}.out')
        if not (os.path.exists(out) and any(line.strip().startswith('DONE ') for line in open(out))):
            residual.append(i)
            residual_rows += nr
            chunk_stats.append((i, nr, None, None, None, None))
            continue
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
        assert cl == 0 and cv == 0 and cf == 0, (i, 'nonzero leaves/valid/found', cl, cv, cf)
        total_nodes += cn; total_leaves += cl; total_valid += cv; total_found += cf
        total_rows += nr
        chunk_stats.append((i, nr, cn, cl, cv, cf))

    cpath = os.path.join(CELL, 'search_partial_canonical.txt')
    with open(cpath, 'w') as f:
        f.writelines(canonical)
    with open(os.path.join(CELL, 'search_chunk_stats.txt'), 'w') as f:
        for s in chunk_stats:
            if s[2] is None:
                f.write(f'chunk={s[0]:03d} rows={s[1]} status=OPEN\n')
            else:
                f.write(f'chunk={s[0]:03d} rows={s[1]} nodes={s[2]} leaves={s[3]} valid={s[4]} found={s[5]}\n')
        f.write(f'TOTAL completed_chunks={nch-len(residual)}/{nch} rows={total_rows} nodes={total_nodes} '
                f'leaves={total_leaves} valid={total_valid} found={total_found} residual_chunks={len(residual)} residual_rows={residual_rows}\n')
    with open(os.path.join(CELL, 'search_residual_chunks.txt'), 'w') as f:
        if residual:
            f.write(','.join(map(str, residual)) + '\n')
    summary = dict(total_chunks=nch, completed_chunks=nch - len(residual),
                   completed_rows=total_rows, residual_chunks=len(residual),
                   residual_rows=residual_rows, nodes=total_nodes, leaves=total_leaves,
                   valid=total_valid, found=total_found,
                   canonical_partial_sha256=sha256(cpath), total_width_feasible_rows=nrows)
    with open(os.path.join(CELL, 'search_partial_summary.json'), 'w') as f:
        json.dump(summary, f, indent=2, sort_keys=True)
    print('MERGED_PARTIAL ' + ' '.join(f'{k}={v}' for k, v in sorted(summary.items())))
    if len(residual) == 0:
        # complete: also write the full canonical and merged log files
        vp = os.path.join(CELL, 'search_v7_canonical.txt')
        with open(vp, 'w') as f:
            f.writelines(canonical)
        lp = os.path.join(CELL, 'search_v7_all.out')
        with open(lp, 'w') as f:
            f.writelines(log_lines)
            f.write(f'DONE q=5 rows={nrows} nodes={total_nodes} leaves={total_leaves} valid={total_valid} found={total_found} time=merged\n')
        print(f'COMPLETE rows={nrows} canonical_sha256={sha256(vp)} log_sha256={sha256(lp)}')
    return 0


if __name__ == '__main__':
    sys.exit(main())

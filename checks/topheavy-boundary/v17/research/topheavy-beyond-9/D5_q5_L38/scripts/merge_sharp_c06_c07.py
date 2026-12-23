#!/usr/bin/env python3
"""Merge the 4 subchunks of each of c06,c07 into canonical chunk outputs and
verify the exact per-chunk partition.  Exact integer/SHA operations only."""
import gzip, hashlib, json, os, sys
ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
D = os.path.join(ROOT, 'cells', 'q5_L38', 'sharp_chunks')
SUB = os.path.join(D, 'sub')

def rowkey(line):
    t = tuple(map(int, line.split()))
    a = t[1:5]; ps = t[5:8]; p = (a[0] + 1,) + ps
    return (a, p, t[11], t[13], t[15])

def certkey(rec):
    return (tuple(rec['alpha']), tuple(rec['p']), rec['aq'], rec['m'], rec['rho'])

for c in (6, 7):
    feas_all = []
    cert_lines = []
    feas_keys = set(); cert_keys = set()
    all_chunk_keys = set()
    tot_rows = 0
    for j in range(4):
        tag = f'c{c:02d}{chr(97+j)}'
        fp = os.path.join(SUB, f'q5_L38_{tag}_sharp_feasible.txt')
        cp = os.path.join(SUB, f'q5_L38_{tag}_sharp_farkas.jsonl.gz')
        feas_all.extend(open(fp).readlines())
        with gzip.open(cp, 'rt') as f:
            lines = [l for l in f if l.strip()]
        cert_lines.extend(lines)
        fe = [rowkey(l) for l in open(fp) if l.strip()]
        ce = [certkey(json.loads(l)) for l in lines]
        ch = [rowkey(l) for l in open(os.path.join(SUB, f'chunk_{tag}.txt')) if l.strip()]
        assert len(fe) == len(set(fe)) and len(ce) == len(set(ce))
        assert set(fe).isdisjoint(set(ce))
        assert set(fe) | set(ce) == set(ch)
        feas_keys |= set(fe); cert_keys |= set(ce)
        all_chunk_keys |= set(ch)
        tot_rows += len(ch)
    # full chunk partition
    chunk_lines = open(os.path.join(D, f'chunk_{c:02d}.txt')).readlines()
    chunk_keys = set(rowkey(l) for l in chunk_lines)
    assert len(feas_all) == len(feas_keys) and len(cert_lines) == len(cert_keys)
    assert feas_keys.isdisjoint(cert_keys) and (feas_keys | cert_keys) == chunk_keys
    assert len(chunk_lines) == tot_rows == len(feas_all) + len(cert_lines)
    out_f = os.path.join(D, f'q5_L38_c{c:02d}_sharp_feasible.txt')
    with open(out_f, 'w') as f:
        f.writelines(feas_all)
    out_c = os.path.join(D, f'q5_L38_c{c:02d}_sharp_farkas.jsonl.gz')
    with open(out_c, 'wb') as raw:
        with gzip.GzipFile(fileobj=raw, mode='wb', mtime=0) as gz:
            for l in cert_lines:
                gz.write((l if l.endswith('\n') else l + '\n').encode())
    open(os.path.join(D, f'sharp_c{c:02d}.status'), 'w').write('0\n')
    # summary log
    with open(os.path.join(D, f'sharp_c{c:02d}.log'), 'w') as f:
        f.write(f'MERGED_SUBCHUNKS c{c:02d} rows={len(chunk_lines)} feasible={len(feas_all)} certified={len(cert_lines)} failed=0\n')
    print(f'c{c:02d} rows={len(chunk_lines)} feasible={len(feas_all)} certified={len(cert_lines)}')
print('MERGED_SHARP_C06_C07')

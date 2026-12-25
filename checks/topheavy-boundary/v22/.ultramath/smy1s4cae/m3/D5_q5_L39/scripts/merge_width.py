#!/usr/bin/env python3
"""Merge deterministic width-LP chunk outputs in manifest order into the
canonical q5_L39 files.  Exact integer/SHA operations only."""
import gzip, hashlib, json, os, sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
CELL = os.path.join(ROOT, 'cells', 'q5_L39')
W = os.path.join(CELL, 'width_chunks')


def sha(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


manifest = []
for ln in open(os.path.join(W, 'chunks_manifest.txt')):
    tok = ln.split()
    tag = tok[0]
    vals = dict(x.split('=') for x in tok[1:])
    manifest.append((tag, int(vals['start']), int(vals['end']),
                     int(vals['rows']), vals['sha256']))

feas_lines = []
fail_lines = []
summary = {}
ncert = nrows = nfeas = nfail = 0
cert_all = []
for tag, st, en, nr, h in manifest:
    d = os.path.join(W, tag)
    inp = os.path.join(d, 'sharp_feasible_q5_L39.txt')
    assert sha(inp) == h, ('chunk input sha', tag)
    assert sum(1 for l in open(inp) if l.strip()) == nr
    s = json.load(open(os.path.join(d, 'width_lp_summary.json')))['q5_L39']
    assert s['rows'] == nr, (tag, s)
    fpath = os.path.join(d, 'width_feasible_q5_L39.txt')
    cpath = os.path.join(d, 'width_farkas_q5_L39.jsonl.gz')
    xpath = os.path.join(d, 'width_fail_q5_L39.txt')
    fl = [l for l in open(fpath) if l.strip()]
    xl = [l for l in open(xpath) if l.strip()]
    with gzip.open(cpath, 'rt') as f:
        cl = [l for l in f if l.strip()]
    assert len(fl) == s['feasible'] and len(cl) == s['certified'] and len(xl) == s['failed']
    assert len(fl) + len(cl) + len(xl) == nr
    feas_lines.extend(fl); fail_lines.extend(xl); cert_all.extend(cl)
    summary[f'{tag}'] = s
    nrows += nr; nfeas += len(fl); ncert += len(cl); nfail += len(xl)

assert nfail == 0 and not fail_lines
out_feas = os.path.join(CELL, 'width_feasible_q5_L39.txt')
with open(out_feas, 'w') as f:
    f.writelines(feas_lines)
out_fail = os.path.join(CELL, 'width_fail_q5_L39.txt')
with open(out_fail, 'w') as f:
    f.writelines(fail_lines)
out_cert = os.path.join(CELL, 'width_farkas_q5_L39.jsonl.gz')
with open(out_cert, 'wb') as raw:
    with gzip.GzipFile(fileobj=raw, mode='wb', mtime=0) as gz:
        for l in cert_all:
            gz.write((l if l.endswith('\n') else l + '\n').encode())
with open(os.path.join(CELL, 'width_lp_summary.json'), 'w') as f:
    json.dump({'chunks': summary,
               'total': dict(rows=nrows, feasible=nfeas, certified=ncert, failed=nfail)},
              f, indent=2, sort_keys=True)
print(f'MERGED_WIDTH rows={nrows} feasible={nfeas} certified={ncert} failed={nfail}')
print(f'width_feasible_sha256={sha(out_feas)}')
print(f'width_farkas_gz_sha256={sha(out_cert)}')
print(f'width_fail_sha256={sha(out_fail)}')

#!/usr/bin/env python3
"""Merge the existing depth-28 v2 certificates with the new closures of the
395 profiles of q28_open_residual_v2.json into a canonical v3 file.

Candidate sources for newly covered profiles (in priority order):
  saved_legacy : the 35 valid records already present in
                 research/corrected-depth-6/depth28 (C/D/scan_easy) that
                 were accidentally omitted from v2's merge;
  type_dual    : certs/q28_type_dual.jsonl (closed-form type+degree duals);
  m3_free      : .ultramath/smxzs320m/m3/certs/free_pass1.jsonl (exact
                 rounded-marginal duals for n=10);
  lp_repair    : certs/q28_lp_repair.jsonl (scaled exact repairs);
  extra_cells  : certs/q28_extra_cells.jsonl (complete 460-cell bundle for
                 p=(1,9,0^24)).
Writes certs/q28_residual_v3.jsonl in the expected order of
q28_residual_after_margin.jsonl.  Exact verification is done separately by
verify_depth28_v3.py.
"""
import os, sys, json, hashlib
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
D6 = os.path.join(ROOT, 'research', 'corrected-depth-6', 'depth28')

def read_jsonl(fn):
    if not os.path.exists(fn):
        return []
    out = []
    with open(fn) as f:
        for l in f:
            if l.strip():
                out.append(json.loads(l))
    return out

def sha(fn):
    h = hashlib.sha256()
    with open(fn, 'rb') as f:
        for ch in iter(lambda: f.read(1 << 20), b''):
            h.update(ch)
    return h.hexdigest()

def main():
    expected = [tuple(json.loads(l)['p']) for l in open(os.path.join(D6, 'q28_residual_after_margin.jsonl')) if l.strip()]
    assert len(expected) == 2651 and len(set(expected)) == 2651
    v2 = read_jsonl(os.path.join(D6, 'certs', 'q28_residual_v2.jsonl'))
    byp = {}
    for r in v2:
        byp.setdefault(tuple(r['p']), []).append(r)
    v2prof = set(byp)
    assert len(v2prof) == 2256
    new = {p: [] for p in expected if p not in v2prof}
    assert len(new) == 395, len(new)
    sources = {}
    # saved legacy 35
    saved = []
    for fn in [os.path.join(D6, 'certs', 'q28_residual_C.jsonl'),
               os.path.join(D6, 'certs', 'q28_residual_D.jsonl'),
               os.path.join(D6, 'q28_scan_easy.jsonl')]:
        for r in read_jsonl(fn):
            if tuple(r['p']) in new and r['mode'] == 'free':
                saved.append(r)
    sources['saved'] = saved
    sources['type'] = read_jsonl(os.path.join(HERE, 'certs', 'q28_type_dual.jsonl'))
    m3local = os.path.join(HERE, 'certs', 'm3_free_pass1.jsonl')
    sources['m3'] = read_jsonl(m3local if os.path.exists(m3local) else os.path.join(ROOT, '.ultramath', 'smxzs320m', 'm3', 'certs', 'free_pass1.jsonl'))
    sources['lp'] = read_jsonl(os.path.join(HERE, 'certs', 'q28_lp_repair.jsonl'))
    sources['cells'] = read_jsonl(os.path.join(HERE, 'certs', 'q28_extra_cells.jsonl'))
    # group free records by profile for each source
    bysrc = {}
    for name in ('saved', 'type', 'm3', 'lp'):
        d = {}
        for r in sources[name]:
            if r['mode'] == 'free':
                d.setdefault(tuple(r['p']), []).append(r)
        bysrc[name] = d
    cellby = {}
    for r in sources['cells']:
        cellby.setdefault(tuple(r['p']), []).append(r)
    chosen = {}
    stats = Counter()
    for p in new:
        done = False
        for name in ('saved', 'type', 'm3', 'lp'):
            recs = bysrc[name].get(p, [])
            if recs:
                assert len(recs) == 1, (name, p, len(recs))
                chosen[p] = [recs[0]]
                stats[name] += 1
                done = True
                break
        if not done:
            recs = cellby.get(p, [])
            keys = set((str(r['lam']), str(r['mu']), int(r['op'])) for r in recs)
            assert len(recs) == 460 and len(keys) == 460, (p, len(recs), len(keys))
            chosen[p] = recs
            stats['cells'] += 1
    missing = [p for p in expected if p not in byp and p not in chosen]
    assert not missing, missing[:5]
    outfn = os.path.join(HERE, 'certs', 'q28_residual_v3.jsonl')
    nrec = 0
    with open(outfn, 'w') as fo:
        for p in expected:
            recs = byp.get(p) or chosen[p]
            for r in recs:
                fo.write(json.dumps(r, separators=(',', ':')) + '\n')
                nrec += 1
    print('expected profiles', len(expected), 'v2', len(v2prof), 'new', len(new))
    print('new source stats', dict(stats))
    print('v3 records', nrec, 'sha256', sha(outfn))

if __name__ == '__main__':
    main()

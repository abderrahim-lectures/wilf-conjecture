#!/usr/bin/env python3
"""Exact re-verification of the 212 depth-28 boundary coarse-cell dual records.

Uses a verbatim local copy `verify_certs_exact.py` of
research/corrected-depth-6/depth28/verify_certs.py (SHA-256
41206c38a907aacaac2ed827a96c295f09640038ee1cdd0fa4800ce91c547da8), which
rebuilds the cell model from the definitions and checks dual feasibility on
ALL variables in exact int/Fraction arithmetic.  All metric assertions in
this script are exact Fraction/int; no float is used.
"""
import os, sys, json, hashlib, time, argparse
from fractions import Fraction as F
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_certs_exact as V

REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
BDFILE = os.path.join(REPO, 'research', 'corrected-depth-6', 'depth28',
                      'certs', 'q28_boundary_fast.jsonl')
EXPECTED_SHA = 'd38ab1d8a01129d3529d47f51f928d3743e393ebd050014a8a9d5644313dc776'
COARSE_KEYS = [('0', '0', 0), ('0', '1/2', 1), ('1/2', '1/2', 0), ('1/2', '1', 1)]

def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()

def boundary_profiles(q):
    out = set()
    for n in (q - 1, q):
        for p2 in range(1, n):
            out.add((n - p2, p2) + (0,) * (q - 4))
    return out

def work(rec):
    return tuple(rec['p']), (str(rec['lam']), str(rec['mu']), int(rec['op'])), V.check_cell(rec, 28)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--procs', type=int, default=2)
    ap.add_argument('--out', default=os.path.join(HERE, 'boundary_q28_audit.json'))
    a = ap.parse_args()
    assert a.procs <= 2, 'keep parallelism modest (<=2 worker processes)'
    t0 = time.time()
    h = sha256_file(BDFILE)
    assert h == EXPECTED_SHA, (h, EXPECTED_SHA)
    recs = [json.loads(l) for l in open(BDFILE) if l.strip()]
    assert len(recs) == 212
    bexp = boundary_profiles(28)
    assert len(bexp) == 53
    seen = set()
    for r in recs:
        p = tuple(r['p'])
        assert r['q'] == 28 and r['n'] == sum(p) and len(p) == 26 and p[0] >= 1
        assert r['mode'] == 'cell' and p in bexp
        key = (str(r['lam']), str(r['mu']), int(r['op']))
        assert key in COARSE_KEYS
        assert (p, key) not in seen
        seen.add((p, key))
    assert seen == {(p, k) for p in bexp for k in COARSE_KEYS}
    minLB = None; minLBinfo = None
    per_n = {}
    bad = 0
    with Pool(a.procs) as pool:
        for p, key, lb in pool.imap_unordered(work, recs, chunksize=4):
            n = sum(p)
            st = per_n.setdefault(n, {'records': 0, 'profiles': set(), 'min': None, 'mininfo': None})
            st['records'] += 1
            st['profiles'].add(p)
            if st['min'] is None or lb < st['min']:
                st['min'] = lb; st['mininfo'] = (p, key)
            if minLB is None or lb < minLB:
                minLB = lb; minLBinfo = (p, key)
            assert lb > -1, ('LB not > -1', p, key, lb)
    assert not bad
    out = {
        'q': 28,
        'file': BDFILE,
        'sha256': h,
        'records': len(recs),
        'profiles': len(bexp),
        'per_n': {
            str(n): {
                'records': st['records'],
                'profiles': len(st['profiles']),
                'min_lb': [st['min'].numerator, st['min'].denominator],
                'min_lb_at_profile': list(st['mininfo'][0]),
                'min_lb_at_cell': list(st['mininfo'][1]),
            } for n, st in sorted(per_n.items())
        },
        'global_min_lb': [minLB.numerator, minLB.denominator],
        'global_min_lb_at_profile': list(minLBinfo[0]),
        'global_min_lb_at_cell': list(minLBinfo[1]),
        'all_lb_gt_neg_one': True,
    }
    with open(a.out, 'w') as f:
        json.dump(out, f, indent=1, sort_keys=True)
    print('BOUNDARY q=28 exact dual verification PASSED')
    print('records=%d profiles=%d sha256=%s' % (len(recs), len(bexp), h))
    for n in sorted(per_n):
        st = per_n[n]
        print('  n=%d profiles=%d records=%d min_lb=%d/%d' % (
            n, len(st['profiles']), st['records'],
            st['min'].numerator, st['min'].denominator))
    print('global_min_lb=%d/%d at p=%s cell=%s' % (
        minLB.numerator, minLB.denominator, list(minLBinfo[0]), list(minLBinfo[1])))
    print('elapsed=%.1fs' % (time.time() - t0))

if __name__ == '__main__':
    main()

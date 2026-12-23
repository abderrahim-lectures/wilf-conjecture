#!/usr/bin/env python3
"""Independently verify a free-record certificate file for the q=28 residual set."""
import os, sys, json, time, hashlib
from multiprocessing import Pool
from fractions import Fraction as F
import audit_depth28 as A

Q = 28
def work(rec):
    p = tuple(rec['p'])
    lb = A.check_free(rec, Q)
    return p, lb

def main():
    fn = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                                             'certs/q28_free_slice.jsonl')
    procs = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    t0 = time.time()
    recs = [json.loads(l) for l in open(fn) if l.strip()]
    # expected residual from cap table q=28, independent Jmin
    T = {}
    for line in open(A.TABLE):
        r = json.loads(line)
        if r['q'] == Q:
            T[r['n']] = r['J']
    exp = A.exp_residual(Q, T)
    seen = set(); pern = {}; minLB = None; minKey = None
    with Pool(procs) as pool:
        for p, lb in pool.imap_unordered(work, recs, chunksize=2):
            assert p not in seen, ('dup', p)
            assert p in exp, ('not residual', p)
            seen.add(p)
            n = sum(p)
            st = pern.setdefault(n, {'cnt': 0, 'minlb': None})
            st['cnt'] += 1
            if st['minlb'] is None or lb < st['minlb']:
                st['minlb'] = lb
            if minLB is None or lb < minLB:
                minLB = lb; minKey = p
    h = hashlib.sha256(open(fn, 'rb').read()).hexdigest()
    print('SHA256', h, fn)
    print('verified free records=%d distinct profiles=%d expected residual universe=%d' % (len(recs), len(seen), len(exp)))
    for n in sorted(pern):
        print('  n=%2d certified=%4d minLB=%s (%.6f)' % (n, pern[n]['cnt'], pern[n]['minlb'], float(pern[n]['minlb'])))
    print('EXACT minLB=%s (%.9f) at n=%d p=%s' % (minLB, float(minLB), sum(minKey), list(minKey)))
    print('OWN SLICE EXACT VERIFICATION PASSED elapsed=%.1fs' % (time.time() - t0))

if __name__ == '__main__':
    main()

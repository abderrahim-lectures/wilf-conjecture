#!/usr/bin/env python3
"""Parallel wrapper around audit_q9.verify_record; exact Fraction checks.
Usage: python3 audit_q9_parallel.py certfile [nproc]
"""
import sys, os, json, gzip, time
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from audit_q9 import verify_record, Phi, Bfun, Q, all_profiles, cell_list
from fractions import Fraction as F

def work_line(line):
    if not line.strip(): return None
    rec = json.loads(line)
    lbphi, lbB, key = verify_record(rec)
    return (key, lbphi, lbB, sum(key[0]))

def main():
    fn = sys.argv[1]
    ncpu = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    op = gzip.open if fn.endswith('.gz') else open
    t0 = time.time(); seen = {}; nlp = 0
    minphi = None; minB = None; per = {}
    with op(fn, 'rt') as f, Pool(ncpu) as pool:
        for res in pool.imap_unordered(work_line, f, chunksize=50):
            if res is None: continue
            key, lbphi, lbB, n = res
            if key in seen: raise AssertionError(('duplicate case', key))
            seen[key] = lbB; nlp += 1
            if minphi is None or lbphi < minphi[0]: minphi = (lbphi, key)
            if minB is None or lbB < minB[0]: minB = (lbB, key)
            if n not in per or lbB < per[n][0]: per[n] = (lbB, key)
    expected = set()
    for n in range(3, 9):
        for p in all_profiles(n, Q):
            for lam, mu, opn in cell_list(Q):
                expected.add((tuple(p), str(lam), str(mu), bool(opn)))
    if seen.keys() != expected:
        raise AssertionError(('coverage mismatch', len(seen), len(expected),
                              list(expected - set(seen))[:3], list(set(seen) - expected)[:3]))
    print('EXACT VERIFICATION PASSED')
    print('cases', nlp, 'min lb_Phi', minphi, 'min lb_W0-B9', minB)
    print('min slack above -1:', minB[0] + 1, 'time %.2fs' % (time.time() - t0))
    for n in sorted(per): print('per n', n, 'min lb_W0-B9', per[n][0], float(per[n][0]), 'at', per[n][1])
    # top-layer propagation
    margins = {nu: per[nu][0] for nu in range(3, 9) if nu in per}
    for n in range(3, 9):
        for p8 in range(1, n):
            nu = n - p8
            if nu >= 3 and nu not in margins: continue
            margin = F(0) if nu == 1 else (F(9) if nu == 2 else margins[nu])
            req = F(Bfun(Q, n) - Bfun(Q, nu) - Phi(Q, n) + Phi(Q, nu)) - F(p8 * (3 * p8 + 1), 2)
            assert margin >= req, ('top-layer margin failed', n, p8, nu, margin, req)
    print('TOP-LAYER PROPAGATION CHECK PASSED for n=3..8')

if __name__ == '__main__':
    main()

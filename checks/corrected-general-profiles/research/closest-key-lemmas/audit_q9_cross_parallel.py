#!/usr/bin/env python3
"""Parallel exact cross-audit using the reference qmodel_ref builder."""
import sys, os, json, gzip, time
from multiprocessing import Pool
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qmodel_ref import build_model, all_profiles, cell_list
from audit_q9 import Phi, Bfun

def verify_lp(model, y_pairs):
    cvec = [F(x) for x in model['c']]
    N = len(cvec); rows = model['rows']; M = len(rows)
    acc = [F(0)] * N; dual = F(0); seen = set()
    for i, num, den in y_pairs:
        if not (0 <= i < M): raise AssertionError(('row index', i, M))
        if i in seen: raise AssertionError(('duplicate row', i))
        seen.add(i)
        yi = F(num, den)
        if yi > 0: raise AssertionError(('positive dual', i, yi))
        d, ub = rows[i]
        for k, v in d.items(): acc[k] += yi * v
        dual += yi * ub
    for k in range(N):
        if acc[k] > cvec[k]:
            raise AssertionError(('dual infeasible', k, acc[k], cvec[k]))
    return F(model['const']) + dual

def work_line(line):
    if not line.strip(): return None
    rec = json.loads(line)
    p = tuple(rec['p']); lam = F(rec['lam']); mu = F(rec['mu']); opn = bool(rec['op'])
    m = build_model(p, lam, mu, opn, with_C=False, q=9)
    lbphi = verify_lp(m, rec['y'])
    n = sum(p); shift = Phi(9, n) - Bfun(9, n); lbB = lbphi + shift
    if lbB <= F(-1): raise AssertionError(('B bound <= -1', p, lam, mu, opn, lbB))
    return ((p, rec['lam'], rec['mu'], opn), lbphi, lbB, n)

def main():
    fn = sys.argv[1]; ncpu = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    op = gzip.open if fn.endswith('.gz') else open
    t0 = time.time(); seen = set(); nlp = 0; minB = None; per = {}
    with op(fn, 'rt') as f, Pool(ncpu) as pool:
        for res in pool.imap_unordered(work_line, f, chunksize=50):
            if res is None: continue
            key, lbphi, lbB, n = res
            if key in seen: raise AssertionError(('duplicate', key))
            seen.add(key); nlp += 1
            if minB is None or lbB < minB[0]: minB = (lbB, key)
            if n not in per or lbB < per[n][0]: per[n] = (lbB, key)
    expected = set()
    for n in range(3, 9):
        for p in all_profiles(n, 9):
            for lam, mu, opn in cell_list(9):
                expected.add((tuple(p), str(lam), str(mu), bool(opn)))
    if seen != expected:
        raise AssertionError(('coverage mismatch', len(seen), len(expected),
                              list(expected - seen)[:3], list(seen - expected)[:3]))
    print('CROSS-AUDIT PASSED')
    print('cases', nlp, 'min lb_B', minB)
    for n in sorted(per): print('per n', n, 'min lb_B', per[n][0], float(per[n][0]), 'at', per[n][1])
    print('time %.2fs' % (time.time() - t0))

if __name__ == '__main__': main()

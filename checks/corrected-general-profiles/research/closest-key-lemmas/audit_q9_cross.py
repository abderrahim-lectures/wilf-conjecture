#!/usr/bin/env python3
"""Independent cross-audit of the depth-9 B_9 certificates using the
reference general-q model builder qmodel_ref.py (a copy of the verified
member qmodel.py used for q=8 certificates).  Exact fractions.Fraction
arithmetic only; no floating point in any check."""
import sys, os, json, gzip, time
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from qmodel_ref import build_model, all_profiles, cell_list, Q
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

def main():
    files = sys.argv[1:]
    seen = set(); nlp = 0; minB = None; per = {}
    t0 = time.time()
    for fn in files:
        op = gzip.open if fn.endswith('.gz') else open
        with op(fn, 'rt') as f:
            for line in f:
                if not line.strip(): continue
                rec = json.loads(line)
                p = tuple(rec['p']); lam = F(rec['lam']); mu = F(rec['mu']); opn = bool(rec['op'])
                m = build_model(p, lam, mu, opn, with_C=False, q=9)
                lb_phi = verify_lp(m, rec['y'])
                n = sum(p); shift = Phi(9, n) - Bfun(9, n)
                lb_B = lb_phi + shift
                if lb_B <= F(-1): raise AssertionError(('B bound <= -1', p, lb_phi, lb_B))
                key = (p, rec['lam'], rec['mu'], opn)
                if key in seen: raise AssertionError(('duplicate', key))
                seen.add(key); nlp += 1
                if minB is None or lb_B < minB[0]: minB = (lb_B, key)
                if n not in per or lb_B < per[n][0]: per[n] = (lb_B, key)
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

if __name__ == '__main__':
    main()

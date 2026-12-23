#!/usr/bin/env python3
"""Exact verifier for cellwise_n4_q3_8.json.

Recomputes every type-window LP model from (q,p,lambda,mu,open) using
scripts/typewindow.py and checks every rational dual certificate exactly
on every variable (Python int / fractions.Fraction only).  Also checks
that the certificate covers every cell of cells(q) for every profile
(a,b) with a+b=3, a in 0..3, q in 3..8.
"""
import sys, os, json, hashlib
from fractions import Fraction as F
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'scripts'))
from typewindow import model, cells, profile_cache

CERT = os.path.join(HERE, 'certs', 'cellwise_n4_q3_8.json')

def check_dual(m, y):
    """Independent exact check of dual y = list of [row, num, den]."""
    N = m['N']; acc = {}
    for item in y:
        assert len(item) == 3, ('bad dual item', item)
        ri, num, den = item
        assert isinstance(ri, int) and 0 <= ri < len(m['rows']), ('bad row', ri)
        assert isinstance(num, int) and isinstance(den, int) and den > 0
        yi = F(num, den)
        assert yi <= 0, ('dual positive', ri, yi)
        d, ub = m['rows'][ri]
        for k, a in d.items():
            acc[k] = acc.get(k, F(0)) + yi * F(a)
        # objective const handled below
    # recompute dual objective separately with duplicate check
    seen = set()
    dobj = F(0)
    for ri, num, den in y:
        assert ri not in seen, ('duplicate row', ri)
        seen.add(ri)
        yi = F(num, den)
        d, ub = m['rows'][ri]
        dobj += yi * F(ub)
    for k in range(N):
        assert acc.get(k, F(0)) <= m['c'][k], ('infeasible dual', k, acc.get(k, F(0)), m['c'][k])
    return m['const'] + dobj

def verify(path=CERT):
    data = json.load(open(path))
    by = {}
    for r in data:
        by.setdefault((r['q'], r['a'], r['b']), {})[tuple(r['cell'])] = r
    total = 0
    results = []
    for q in range(3, 9):
        expected_cells = [(str(lam), str(mu), bool(op)) for (lam, mu, op) in cells(q)]
        for a in range(4):
            b = 3 - a
            p = tuple([a + 1, b] + [0] * (q - 3))
            assert len(p) == q - 1
            cache = profile_cache(p, q)
            key = (q, a, b)
            assert key in by, ('missing profile', key)
            got = by[key]
            assert set(got.keys()) == set(expected_cells), ('cell set mismatch', key)
            lbs = []
            for (lam_s, mu_s, op) in expected_cells:
                rec = got[(lam_s, mu_s, op)]
                assert rec['p'] == list(p)
                lam = F(lam_s); mu = F(mu_s)
                assert (lam_s, mu_s, op) == (str(lam), str(mu), op)
                m = model(p, q, lam, mu, op, cache=cache)
                assert rec['N'] == m['N'] and rec['nrows'] == len(m['rows']), ('model shape', key, lam_s, mu_s, op)
                assert rec['lb'] is not None, ('no lb', key, lam_s, mu_s, op)
                lb = check_dual(m, rec['y'])
                lb_rec = F(rec['lb'][0], rec['lb'][1])
                assert lb == lb_rec, ('lb mismatch', key, lam_s, mu_s, op, lb, lb_rec)
                lbs.append((lam, mu, op, lb))
                total += 1
            results.append((q, a, b, p, lbs))
    return results, total

if __name__ == '__main__':
    res, total = verify()
    print('cellwise_n4_q3_8.json verified: records =', total)
    print('sha256 =', hashlib.sha256(open(CERT, 'rb').read()).hexdigest())
    for q, a, b, p, lbs in res:
        print(f'q={q} a={a} b={b} p={p} cells={len(lbs)} minLB={min(x[3] for x in lbs)} L1={[x[3] for x in lbs if x[2] and x[0]==0][0]}')
    print('CELLWISE N4 VERIFICATION PASSED')

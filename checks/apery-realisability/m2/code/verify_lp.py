#!/usr/bin/env python3
"""Exact verifier for the q=5,7 n=3 support-{1,2} cell-free LP duals.
All arithmetic is Python int / Fraction; no floats in any check."""
import json, os, sys
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lp_model as LM

EXPECTED = {
 (4,0): F(-7), (4,1): F(-4), (4,2): F(-1),
 (5,0): F(-12), (5,1): F(-9), (5,2): F(-6),
 (6,0): F(-18), (6,1): F(-15), (6,2): F(-12),
 (7,0): F(-30), (7,1): F(-76,3), (7,2): F(-19),
}

def verify(rec):
    q, n, a, p = rec['q'], rec['n'], rec['a'], rec['p']
    m = LM.build_free(p, q)
    assert m['n'] == n and m['q'] == q
    D = rec['D']
    assert isinstance(D, int) and D > 0
    acc = {}; dobj = 0; seen = set()
    for ri, num in rec['y']:
        assert isinstance(ri, int) and 0 <= ri < len(m['rows']) and ri not in seen
        assert isinstance(num, int) and num <= 0
        seen.add(ri)
        d, ub = m['rows'][ri]
        dobj += num * ub
        for k, coef in d.items():
            acc[k] = acc.get(k, 0) + num * coef
    for k in range(m['N']):
        assert acc.get(k, 0) <= D * m['c'][k], ('dual infeasible', q, n, a, k)
    dualobj = F(m['const']) + F(dobj, D)
    lb = F(rec['lb'][0], rec['lb'][1])
    assert dualobj + LM.Phi(q, n) == lb, (q, n, a, dualobj, lb)
    assert lb == EXPECTED[(q, a)], (q, n, a, lb)
    B = LM.Bfun(q, n)
    assert B == rec['B']
    print(f'LP PASS q={q} n={n} a={a} p={p}: C=W0-rho >= {lb} (B={B}, vars={m["N"]}, rows={len(m["rows"])}, dual_support={len(seen)})')
    return dict(q=q, n=n, a=a, p=p, lb=str(lb), D=D, vars=m['N'], rows=len(m['rows']), support=len(seen))

if __name__ == '__main__':
    recs = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'support_lp_certs.json')))
    assert len(recs) == 12
    out = [verify(r) for r in recs]
    print('EXACT LP DUAL CERTIFICATES PASSED:', len(out), 'records')

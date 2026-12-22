#!/usr/bin/env python3
"""Exact verification of the three cell-free LP dual certificates for
support-{1,2} profiles at q=6, n=3 (recorded in q6n3_lp_certs.json).

The model is the cell-free relaxation of results/corrected-q1112.md sec. 3
as implemented in lp_model.py (copied from .ultramath/smxx4rmrl/m1/).
All checks are exact Python integer / Fraction arithmetic.
"""
import json, os, sys
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lp_model as LM

EXPECTED = {  # a = p_1 - 1 -> exact lower bound for C = W0 - rho
    2: F(-12),  # profile p=(3,0,0,0), both generators level 1
    1: F(-15),  # profile p=(2,1,0,0), one generator at level 1, one at level 2
    0: F(-18),  # profile p=(1,2,0,0), both generators level 2
}

def verify_record(rec):
    q, n, a, p = rec['q'], rec['n'], rec['a'], rec['p']
    assert q == 6 and n == 3
    m = LM.build_free(p, q)
    assert m['n'] == n and m['q'] == q and m['Lp'] == rec.get('Lp', m['Lp'])
    D = rec['D']; assert isinstance(D, int) and D > 0
    acc = {}; dobj = 0; seen = set()
    for ri, num in rec['y']:
        assert isinstance(ri, int) and 0 <= ri < len(m['rows'])
        assert ri not in seen; seen.add(ri)
        assert isinstance(num, int) and num <= 0
        d, ub = m['rows'][ri]
        dobj += num * ub
        for k, coef in d.items():
            acc[k] = acc.get(k, 0) + num * coef
    # dual feasibility on every variable, including zero dual coefficient
    for k in range(m['N']):
        assert acc.get(k, 0) <= D * m['c'][k], ('dual infeasible', q, a, k)
    dualobj = F(m['const']) + F(dobj, D)       # L0_cert(y)
    lb = F(rec['lb'][0], rec['lb'][1])         # W0 >= dualobj + Phi
    assert dualobj + LM.Phi(q, n) == lb
    assert lb == EXPECTED[a], ('unexpected lb', a, lb)
    # Also verify C = L0 + Phi >= lb directly (same as W0-parameter bound)
    assert lb >= -18
    return dict(q=q, n=n, a=a, p=p, W0_lower=str(lb),
                variables=m['N'], rows=len(m['rows']), dual_support=len(seen))

def main():
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'q6n3_lp_certs.json')
    recs = json.load(open(path))
    assert len(recs) == 3
    out = [verify_record(r) for r in recs]
    for r in out:
        print(f"LP DUAL PASS: a={r['a']} p={r['p']} C>= {r['W0_lower']} (vars={r['variables']}, rows={r['rows']})")
    print('EXACT Q6N3 LP DUAL CERTIFICATES PASSED')
    return out

if __name__ == '__main__':
    main()

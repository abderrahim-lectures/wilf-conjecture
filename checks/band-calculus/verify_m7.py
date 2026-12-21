#!/usr/bin/env python3
"""Exact checks for the accepted m7 theorem (non-attainment of L_q(3))."""
import json, os, sys
from math import comb
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import Phi, Bfun, Lfun, Lterm

def main():
    out = {}
    # Theorem 1 arithmetic: unique minimiser k* = floor(3(q+1)/4), q=8..500
    rows=[]
    for q in range(8, 501):
        kstar = (3 * (q + 1)) // 4
        vals = [Lterm(q, 3, k) for k in range(1, q + 1)]
        mn = min(vals)
        ks = [k for k in range(1, q + 1) if Lterm(q, 3, k) == mn]
        assert ks == [kstar], (q, ks, kstar)
        assert kstar <= q - 2 and 3 * kstar >= 2 * q + 2
        A = (q + 4) // 4  # ceil((q+1)/4)
        closed = A * comb(A + 2, 2) - (A - 1) * comb(q + 3 - A, 2) - 3
        assert mn == closed == Lfun(q, 3), (q, mn, closed)
        assert mn < Phi(q, 3)
        if q <= 20:
            rows.append((q, kstar, mn, Bfun(q, 3), Phi(q, 3)))
    out['theorem1_n3_q8_500'] = {'checked': 493, 'failures': 0,
                                  'table_q8_20': rows}
    # Proposition 2 criterion grid 3<=n<=20, 8<=q<=120, n<=q-1
    crit=[]; eqphi=[]; exc=[]
    for n in range(3, 21):
        for q in range(max(8, n + 1), 121):
            vals=[Lterm(q,n,k) for k in range(1,q+1)]
            mn=min(vals); ks=[k for k in range(1,q+1) if Lterm(q,n,k)==mn]
            L=Lfun(q,n); P=Phi(q,n)
            if L==P:
                eqphi.append((q,n,ks)); continue
            if len(ks)==1:
                k=ks[0]
                if k<=q-2 and k>=(q+1)/2 and 3*k>=2*q+2:
                    crit.append((q,n,k)); continue
            exc.append((q,n,ks,L,P))
    assert len(crit)==1941, len(crit)
    assert eqphi==[(8,7,[7])], eqphi
    assert exc==[(16,4,[12,13],-1544,-800)], exc
    out['proposition2_grid'] = {'criterion_count': len(crit),
                                'L_eq_Phi': eqphi, 'exceptions': exc}
    out['status']='PASS'
    here=os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here,'cert_m7.json'),'w') as f:
        json.dump(out,f,indent=1,sort_keys=True)
    print(json.dumps(out,indent=1,sort_keys=True))
    print('M7 NON-ATTAINMENT THEOREM ARITHMETIC: PASS')

if __name__=='__main__':
    main()

#!/usr/bin/env python3
"""Validate residual_q4_n7.txt and residual_q4_n8.txt rows exactly."""
from math import comb
from collections import Counter
from carry_cap import carry_capacity

def check_file(n,fn):
    rows=[tuple(map(int,l.split())) for l in open(fn).read().splitlines()[1:]]
    cols='n p1 p2 p3 al1 al2 al3 A P H delta LT L m e rho WT W0T cap4'.split()
    assert len(cols)==19
    for s in rows:
        d=dict(zip(cols,s))
        assert d['n']==n
        p1,p2,p3=d['p1'],d['p2'],d['p3']; assert p1+p2+p3==n and p1>=1
        a1,a2,a3=d['al1'],d['al2'],d['al3']
        assert a1==p1-1 and a2>=p2 and a3>=p3
        H=1+a1+a2+a3; delta=2*a1+a2; LT=3+delta; L=H+LT
        assert (d['H'],d['delta'],d['LT'],d['L'])==(H,delta,LT,L)
        A,P,m,e,rho=d['A'],d['P'],d['m'],d['e'],d['rho']
        assert m==H+A+P and e==n+P and L>=18 and P>=2
        assert rho==4*m-e*L-1 and 0<=rho<=m-2
        assert P*(L-4)<=comb(n,3)
        WT=(e+A)*LT-(3*m-rho); W0T=WT-(p3+P+A)*delta
        assert (d['WT'],d['W0T'])==(WT,W0T) and WT>=0 and W0T>=0
        assert m>=20 and 3*e<m
        assert 2*(m-e)*(L-1) >= (n-1)*(e+1)
        b={1:a1,2:p2,3:p3}
        assert a2-p2 <= carry_capacity(4,b,2,rho,m)
        assert a3-p3 <= carry_capacity(4,b,3,rho,m)
        c4=carry_capacity(4,b,4,rho,m)
        assert A<=c4 and d['cap4']==c4
    print(f'{fn}: {len(rows)} residual signatures validated; P={dict(Counter(r[8] for r in rows))}; L={dict(sorted(Counter(r[12] for r in rows).items()))}')
    return rows

if __name__=='__main__':
    check_file(7,'residual_q4_n7.txt')
    check_file(8,'residual_q4_n8.txt')
    print('ALL RESIDUAL SIGNATURE CHECKS PASSED')

#!/usr/bin/env python3
"""Exact mixed-level saturated-sumset family model (d9).
For levels u_i in 1..q-1 and generic superincreasing offsets, every multiset M
of size r>=2 with level t(M)=sum u_i + floor(sum theta_i -(r-1)alpha)<=q
is an exact-length decomposable Apery element, and
W0-Phi_q(n)=K_q(n)+rho-n*L_p+sum_{M:t<=q}(n(q-t)-q),
K_q(n)=n(n-1)(q-1)+C(n+q-2,q-1)-n^2, L_p=sum(u_i-1).
"""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb

def Phi(q,n): return n*n-comb(n+q-2,q-1)
def K(q,n): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n

def model(q,levels,alpha,thetas):
    n=1+len(levels); Lp=sum(u-1 for u in levels)
    tot=K(q,n)-n*Lp
    nB=len(levels)
    for r in range(2,q+1):
        for tup in combinations_with_replacement(range(nB),r):
            S=sum(levels[i] for i in tup)
            t=S+(sum(thetas[i] for i in tup)-(r-1)*alpha).__floor__()
            if 1<=t<=q: tot+=n*(q-t)-q
    return tot

if __name__=='__main__':
    # rational grid scan over small allocations at q=7 and 8; report min slack
    for q in [7,8]:
        best=(10**9,None)
        for nB in range(1,5):
            n=nB+1
            for levels in combinations_with_replacement(range(1,q),nB):
                for ai in range(0,11):
                    alpha=F(ai,10)
                    # theta grid small (0, .5)
                    for th in product([F(0),F(1,2),F(9,10)],repeat=nB):
                        val=model(q,levels,alpha,list(th))
                        if val<best[0]: best=(val,(levels,alpha,th))
        print(f'q={q} grid min slack={best[0]} at levels={best[1][0]} alpha={best[1][1]} theta={best[1][2]}')
    print('closed form: K_q(n)+rho-n*L_p+sum_{M:t(M)<=q}(n(q-t(M))-q), t(M)=sum u_i+floor(sum theta_i-(r-1)alpha)')

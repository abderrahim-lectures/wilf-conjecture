#!/usr/bin/env python3
"""Strong gap for concentrated n=2 semigroups S=<m,m+t> U [qm-rho,inf)."""
from math import comb
import sys, random
def strong_gap_n2(m,t,rho,q):
    # B={m+t}; H=<m,m+t>. Ap elements j*(m+t), j=0..m-1 if gcd=1 (need gcd=1)
    # S conductor c=qm-rho; Ap(S) elements min(jb, c+((r-c)%m)) but decomposable count:
    # conc.py logic: X elements from H with W_r<c+m, r not in {0,t}; each W corresponds j.
    from math import gcd
    if gcd(m,t)!=1: return None
    b=m+t; c=q*m-rho
    if t> m-rho-1: return None
    # residue r=j*t mod m; W_r=j*b for j=0..m-1
    # conductor condition c-1 notin H: W_{r0}>c-1, r0=(m-1-rho)%m
    r0=(m-1-rho)%m
    # find j0 with j0*t % m == r0
    inv=pow(t,-1,m)
    j0=(r0*inv)%m
    W0=j0*b if j0>0 else 0
    if W0<=c-1: return None
    n=2
    K=n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n
    # b_j counts r not 0,t with W_r<c+m; W_r=j*b; r=j*t mod m; exclude j=0 and j=1 (t)
    s=K
    for j in range(2,m):
        W=j*b
        if W>=c+m: break
        lev=(W+rho)//m
        if 2<=lev<=q:
            s += (n*(q-lev)-q)
    return s

if __name__=='__main__':
    # scan m up to 60, all rho<min(278,m), t, q valid
    best=(10**9,None); cnt=0
    for m in range(3,61):
        for rho in range(0,min(278,m)):
            for t in range(1,m-rho):
                from math import gcd
                if gcd(m,t)!=1: continue
                b=m+t; inv=pow(t,-1,m)
                # q valid: c=qm-rho, c-1<W_r0? W_r0 = j0*b; condition W_r0 > qm-rho-1
                r0=(m-1-rho)%m; j0=(r0*inv)%m
                W0=j0*b if j0>0 else 0
                # need qm-rho-1 < W0 -> q < (W0+rho+1)/m ; also c>m -> q>1?
                qmax=(W0+rho)//m  # q <= floor((W0+rho)/m)? qm-rho-1 < W0 => qm <= W0+rho => q <= (W0+rho)//m
                for q in range(4,qmax+1):
                    sg=strong_gap_n2(m,t,rho,q)
                    if sg is None: continue
                    cnt+=1
                    if sg<best[0]: best=(sg,(m,t,rho,q))
                    if sg<0 and rho<278:
                        print("NEG n2",m,t,rho,q,sg,flush=True)
    print("done cnt",cnt,"best",best)

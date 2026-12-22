#!/usr/bin/env python3
"""Exact verification from definitions of general-profile strong-form counterexamples
for q=4..8 (profiles (1,1,0..) with n=2, and (1,2,0..) with n=3).
All satisfy the unshifted bound W0 >= Phi_q(n), but W0-rho < Phi_q(n)."""
from math import comb

examples=[
 # (q,m,rho,gens,expected profile p1..p_{q-1})
 (5,4,2,[4,7],(1,1,0,0)),
 (4,5,3,[5,7],(1,1,0)),
 (4,10,7,[10,13,14],(1,2,0)),
 (5,17,13,[17,21,22],(1,2,0,0)),
 (6,31,26,[31,36,37],(1,2,0,0,0)),
 (7,39,34,[39,44,46],(1,2,0,0,0,0)),
 (8,52,47,[52,57,60],(1,2,0,0,0,0,0)),
]
for q,m,rho,gens,expect in examples:
    c=q*m-rho
    assert 0<=rho<m and (c+m-1)//m==q
    N=c+m+5; S=[False]*N; S[0]=True
    for s in range(N):
        if S[s]:
            for g in gens:
                if s+g<N: S[s+g]=True
    for s in range(c,N): S[s]=True
    assert not S[c-1]
    pos=[s for s in range(1,c) if S[s]]
    sums2=set()
    for a in pos:
        for b in pos:
            if a+b<c+m: sums2.add(a+b)
    P=[s for s in range(1,c+m) if S[s] and s not in sums2]
    sc=set(P)
    W=[next(x for x in range(r,c+m+1,m) if S[x]) for r in range(m)]
    X=[w for w in W if w>0]
    def lev(w): return (w+rho)//m
    p=[0]*(q+1)
    for w in P:
        if w<c: p[lev(w)]+=1
    n=sum(p)
    alpha=[0]*(q+1); alpha[0]=1
    for w in X:
        j=lev(w)
        if j<=q-1: alpha[j]+=1
        elif j==q and w not in sc: alpha[q]+=1
    dq=sum(alpha); L=sum((q-i)*alpha[i] for i in range(q))
    W0=n*L-q*dq+rho
    phi=n*n-comb(n+q-2,q-1)
    W_wilf=len(P)*L-c
    print(f'q={q} m={m} rho={rho} gens={gens} c={c} profile={tuple(p[1:q])} n={n}')
    print(f'   alpha={alpha} dq={dq} |L|={L} W0={W0} Phi_q(n)={phi} strong gap={W0-rho-phi} unshifted gap={W0-phi} W={W_wilf}')
    assert tuple(p[1:q])==expect
    assert W0>=phi
    assert W0-rho<phi
print('ALL STRONG-FORM GENERAL-PROFILE COUNTEREXAMPLES VERIFIED FROM DEFINITIONS')

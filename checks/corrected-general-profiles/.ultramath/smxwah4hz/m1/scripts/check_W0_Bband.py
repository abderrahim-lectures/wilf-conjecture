#!/usr/bin/env python3
"""Check W0(S) >= B_q(n) for all enumerated depth-q semigroups (small m)."""
import sys
from math import comb
sys.path.insert(0,'scripts')
from enum_q9_ground import gen_kunz_maxq_streaming, invariants

def Bband(q,n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))

def inv_general(x,m,q):
    w=[0]*m
    for i in range(1,m): w[i]=i+m*x[i-1]
    c=max(w)-m+1; rho=q*m-c
    wset=set(w); D=set()
    for j in range(1,m):
        for k in range(1,m):
            s=w[j]+w[k]
            if s in wset: D.add(s)
    P=[m]+[w[i] for i in range(1,m) if w[i] not in D]
    n=sum(1 for p in P if p<c)
    pq=sum(1 for p in P if p>=c)
    dq=m-pq
    alpha=[0]*(q+1)
    for xx in wset:
        j=(xx+rho)//m
        if j<=q: alpha[j]+=1
    L=sum((q-i)*alpha[i] for i in range(q))
    W0=n*L-q*dq+rho
    p=[0]*(q-1)
    for pp in P:
        if pp<c:
            j=(pp+rho)//m
            if 1<=j<=q-1: p[j-1]+=1
    return n,rho,W0,tuple(p)

for q,mlo,mhi in [(4,2,10),(5,2,9),(6,2,8),(7,2,8),(8,2,8),(9,2,9)]:
    cnt=0; bad=0; worst=None
    for m in range(mlo,mhi+1):
        for x in gen_kunz_maxq_streaming(m,q):
            cnt+=1
            n,rho,W0,p=inv_general(x,m,q)
            slack=W0-Bband(q,n)
            if worst is None or slack<worst[0]:
                worst=(slack,q,m,n,rho,W0,Bband(q,n),p,x)
            if slack<0: bad+=1
    print(f"q={q} m={mlo}..{mhi} cnt={cnt} bad={bad} worst={worst}",flush=True)

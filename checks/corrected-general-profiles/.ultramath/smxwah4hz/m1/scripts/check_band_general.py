#!/usr/bin/env python3
"""Test candidate general-profile band bound:
W0(S) >= B_q(n) + rho - n*L_p,  L_p=sum_{j=1}^{q-1}(j-1)p_j.
Exact integer check over enumerated depth-q Kunz semigroups."""
import sys
from math import comb
sys.path.insert(0, 'scripts')
from enum_q9_ground import gen_kunz_maxq_streaming, invariants

def Bband(q,n):
    return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))

def check(q, mlo, mhi):
    worst = None; cnt=0; bad=0
    for m in range(mlo, mhi+1):
        for x in gen_kunz_maxq_streaming(m, q):
            cnt += 1
            inv = invariants(x, m, q) if q==9 else None
            if q != 9:
                # inline general invariants (copy for arbitrary q)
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
                inv=dict(m=m,x=x,n=n,rho=rho,W0=W0,p=tuple(p))
            n=inv['n']; p=inv['p']; rho=inv['rho']; W0=inv['W0']
            Lp=sum((j-1)*p[j-1] for j in range(1,len(p)+1))
            rhs=Bband(q,n)+rho-n*Lp
            slack=W0-rhs
            if worst is None or slack<worst[0]:
                worst=(slack,q,m,n,p,rho,W0,rhs,x)
            if slack<0: bad+=1
    print(f"q={q} m={mlo}..{mhi}: count={cnt} bad={bad} worst={worst}")
    return bad

if __name__=='__main__':
    for q,mlo,mhi in [(4,2,10),(5,2,9),(6,2,8),(7,2,8),(8,2,8),(9,2,8)]:
        check(q,mlo,mhi)

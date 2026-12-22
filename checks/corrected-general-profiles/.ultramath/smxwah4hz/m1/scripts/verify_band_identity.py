#!/usr/bin/env python3
"""Exact verification of the band identity and Macaulay/order hypotheses
on actual depth-q numerical semigroups (small multiplicity enumeration)."""
import sys
from math import comb
from collections import defaultdict
sys.path.insert(0,'scripts')
from enum_q9_ground import gen_kunz_maxq_streaming

def analyze(x,m,q):
    w=[0]*m
    for i in range(1,m): w[i]=i+m*x[i-1]
    maxw=max(w)
    c=maxw-m+1; rho=q*m-c
    wset=set(w); D=set()
    for j in range(1,m):
        wj=w[j]
        for k in range(1,m):
            s=wj+w[k]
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
    p=tuple(p); assert sum(p)==n
    B=[pp for pp in P if pp<c and pp!=m]
    assert len(B)==n-1
    # exact r-sum sets, minimal length assignment
    seen={}  # sum -> minimal r
    cur={0}
    for r in range(1,q+1):
        nxt=set()
        for s in cur:
            for a in B:
                t=s+a
                if t<=maxw: nxt.add(t)
        cur=nxt
        if r>=2:
            for s in cur:
                if s in wset and s not in seen:
                    seen[s]=r
    D_w={s for s in D if s>0}
    assert set(seen)==D_w, (m,x,set(seen),D_w)
    beta=defaultdict(int)
    for s,r in seen.items():
        if r>=2:
            beta[(r,(s+rho)//m)]+=1
    # h_r^w
    W={}
    for r in range(2,q+1):
        Wr=q+1-r
        for ww in range(1,Wr+1):
            W[(r,ww)]=sum(v for (rr,j),v in beta.items() if rr==r and r<=j<=min(q,r+ww-1))
    Lp=sum((j-1)*p[j-1] for j in range(1,q))
    lhs=W0-rho
    rhs=n*(n-1)*(q-1)-n*Lp+sum(n*sum(W[(r,ww)] for ww in range(1,q+1-r))-q*W[(r,q+1-r)] for r in range(2,q+1))
    assert lhs==rhs, (m,x,lhs,rhs)
    # Macaulay and monotonicity
    H={}
    pref=0
    for ww in range(1,q+1):
        if ww<=q-1: pref+=p[ww-1]
        H[ww]=pref-1
    for r in range(2,q+1):
        Wr=q+1-r
        for ww in range(1,Wr+1):
            Hw=H[ww]
            if r==2:
                assert 2*W[(2,ww)] <= (Hw+1)*Hw
            else:
                assert r*W[(r,ww)] <= (Hw+r-1)*W[(r-1,ww)]
            if ww<Wr: assert W[(r,ww)]<=W[(r,ww+1)]
            if r>=3:
                assert W[(r,ww)]*comb(n+r-3,r-1) <= W[(r-1,ww)]*comb(n+r-2,r)
    # theorem A inequality itself
    Bband=min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))
    assert W0 >= Bband+rho-n*Lp
    return True

if __name__=='__main__':
    q=int(sys.argv[1]); mhi=int(sys.argv[2])
    cnt=0
    for m in range(2,mhi+1):
        for x in gen_kunz_maxq_streaming(m,q):
            analyze(x,m,q); cnt+=1
    print(f"q={q} m<= {mhi}: band identity, Macaulay, order and Theorem A verified on {cnt} semigroups")

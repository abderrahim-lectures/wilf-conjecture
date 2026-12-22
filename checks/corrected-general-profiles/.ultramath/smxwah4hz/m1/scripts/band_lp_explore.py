#!/usr/bin/env python3
"""Float LP exploration of the band relaxation for fixed profiles (exploration only)."""
import sys, itertools, time
import numpy as np
from scipy.optimize import linprog
from math import comb

def profiles(n,q):
    # p_1..p_{q-1}, p1>=1 sum n
    def rec(level, rem):
        if level==q-1:
            yield (rem,); return
        for v in range(rem+1):
            for tail in rec(level+1, rem-v):
                yield (v,)+tail
    for p1 in range(1,n+1):
        for rest in rec(2,n-p1):
            yield (p1,)+rest

def Bband(q,n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))

def solve_band(p,q):
    n=sum(p)
    H=[0]*(q+1)
    # H[w]=sum_{j<=min(w,q-1)} p_j -1 for w>=1
    pref=0
    for w in range(1,q+1):
        if w<=q-1: pref+=p[w-1]
        H[w]=pref-1
    B=[0]*(q+1)
    for r in range(2,q+1): B[r]=comb(n+r-2,r)
    vars=[]; idx={}
    for r in range(2,q+1):
        W=q+1-r
        for w in range(1,W+1):
            idx[(r,w)]=len(vars); vars.append((r,w))
    N=len(vars)
    c=np.zeros(N)
    for i,(r,w) in enumerate(vars):
        c[i]= -q if w==q+1-r else n
    const=n*(n-1)+n*sum(H[w] for w in range(1,q-1))  # sum w=1..q-2
    # inequalities A_ub x <= b_ub
    rows=[]; bs=[]
    def addrow(d,ub):
        row=np.zeros(N)
        for kk,v in d.items(): row[idx[kk]]+=v
        rows.append(row); bs.append(ub)
    # box h<=B_r
    for (r,w),i in idx.items():
        addrow({(r,w):1.0}, float(B[r]))
    # monotone w: h_{r,w} <= h_{r,w+1}
    for r in range(2,q+1):
        W=q+1-r
        for w in range(1,W):
            addrow({(r,w):1.0,(r,w+1):-1.0},0.0)
    # vertical lambda_r,w <= lambda_{r-1,w} for r>=3, w<=q+1-r
    for r in range(3,q+1):
        W=q+1-r
        for w in range(1,W+1):
            addrow({(r,w):1.0/B[r], (r-1,w):-1.0/B[r-1]},0.0)
    # Macaulay r h_r <= (H_w+r-1) h_{r-1} for r>=3; r=2: 2h2 <= (H+1)H
    for w in range(1,q+1):
        Hw=H[w]
        if (2,w) in idx:
            addrow({(2,w):2.0}, float((Hw+1)*Hw))
        for r in range(3,q+1):
            if (r,w) in idx:
                addrow({(r,w):float(r), (r-1,w):-float(Hw+r-1)},0.0)
    res=linprog(c, A_ub=np.array(rows) if rows else None, b_ub=np.array(bs) if bs else None,
                bounds=[(0,None)]*N, method='highs')
    assert res.success, res.message
    return const + res.fun, res.x, H, B, vars, const, c

if __name__=='__main__':
    q=int(sys.argv[1]) if len(sys.argv)>1 else 9
    nlo=int(sys.argv[2]) if len(sys.argv)>2 else 3
    nhi=int(sys.argv[3]) if len(sys.argv)>3 else 5
    for n in range(nlo,nhi+1):
        t=time.time(); best=None; cnt=0
        for p in profiles(n,q):
            val,x,H,B,vars_,const,c = solve_band(p,q)
            cnt+=1
            if best is None or val<best[0]:
                best=(val,p)
        print(f"q={q} n={n} profiles={cnt} min (W0-rho) LP={best[0]:.4f} B={Bband(q,n)} Phi={n*n-comb(n+q-2,q-1)} argmin={best[1]} time={time.time()-t:.1f}",flush=True)

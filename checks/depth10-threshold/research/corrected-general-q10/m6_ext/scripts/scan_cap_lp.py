#!/usr/bin/env python3
"""Parallel float scan of capped-lambda band LP vs B_q(n).
Checks min over lambda of W0-rho lower bound >= B_q(n) for profiles.
"""
import sys, os, time
from math import comb
import numpy as np
from scipy.optimize import linprog
from multiprocessing import Pool

def Bfun(q,n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))

def cap_min(q,p):
    n=sum(p)
    if n==1: return 0.0
    Lp=sum((j-1)*p[j-1] for j in range(1,q))
    P=[0]*(q+1); s=0
    for w in range(1,q):
        s+=p[w-1]; P[w]=s
    vars=[]; idx={}
    for r in range(2,q+1):
        W=q+1-r
        for w in range(1,W+1):
            idx[(r,w)]=len(vars); vars.append((r,w))
    N=len(vars)
    c=np.empty(N)
    bounds=[]
    for k,(r,w) in enumerate(vars):
        Br=comb(n+r-2,r)
        coeff=(-q) if w==q+1-r else n
        c[k]=coeff*Br
        if P[w]>=2:
            ub=comb(P[w]+r-2,r)/Br
        else: ub=0.0
        bounds.append((0.0,ub))
    const=n*(n-1)*(q-1)-n*Lp
    A=[]; b=[]
    for r in range(2,q+1):
        W=q+1-r
        for w in range(1,W):
            row=np.zeros(N); row[idx[(r,w)]]=1; row[idx[(r,w+1)]]=-1
            A.append(row); b.append(0.0)
    for r in range(3,q+1):
        W=q+1-r
        for w in range(1,W+1):
            row=np.zeros(N); row[idx[(r,w)]]=1; row[idx[(r-1,w)]]=-1
            A.append(row); b.append(0.0)
    res=linprog(c, A_ub=np.array(A) if A else None, b_ub=np.array(b) if b else None,
                bounds=bounds, method='highs')
    if not res.success: return None
    return const+res.fun

def profiles_n(n,q):
    parts=q-1
    def rec(i,rem):
        if i==parts: yield (rem,); return
        for v in range(rem+1):
            for t in rec(i+1,rem-v): yield (v,)+t
    for p1 in range(1,n+1):
        for rest in rec(1,n-p1): yield (p1,)+rest

def work(args):
    q,n,p=args
    v=cap_min(q,p)
    return (q,n,p,v)

def main():
    q=int(sys.argv[1]); nmax=int(sys.argv[2]); ncpu=int(sys.argv[3]) if len(sys.argv)>3 else 4
    tasks=[]
    for n in range(2,nmax+1):
        for p in profiles_n(n,q):
            tasks.append((q,n,p))
    t0=time.time(); best=None; bad=[]; done=0
    with Pool(ncpu) as pool:
        for qq,n,p,v in pool.imap_unordered(work,tasks,chunksize=8):
            done+=1
            b=Bfun(q,n)
            m=v-b
            if best is None or m<best[0]: best=(m,n,p,v,b)
            if m < -1e-7:
                bad.append((m,n,p,v,b))
            if done%5000==0: print(f'{done}/{len(tasks)} elapsed {time.time()-t0:.0f}s best {best} bad {len(bad)}',flush=True)
    print('DONE q',q,'nmax',nmax,'tasks',len(tasks),'time',time.time()-t0,'worst',best,'bad',len(bad))
    print('bad sample',bad[:20])

if __name__=='__main__': main()

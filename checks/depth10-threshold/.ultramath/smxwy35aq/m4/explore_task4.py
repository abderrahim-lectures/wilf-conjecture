#!/usr/bin/env python3
from fractions import Fraction as F
from math import comb
import itertools, time, json, sys

def Bterm(q,n,k): return (q-k)*(n*n-comb(n+k-1,k))
def Bfun(q,n): return min(Bterm(q,n,k) for k in range(1,q+1))
def Phifun(q,n): return n*n-comb(n+q-2,q-1)
def Rfun(q,n): return min((q-k)*(n-comb(n+k-1,k)) for k in range(3,q+1))

def profiles(n,q):
    # p_1..p_{q-1}, p_1>=1, sum=n
    def rec(i,rem,prefix):
        if i==q-2:
            yield tuple(prefix+[rem]); return
        for v in range(rem+1):
            yield from rec(i+1,rem-v,prefix+[v])
    for p1 in range(1,n+1):
        yield from rec(1,n-p1,[p1])

def band_integral(p,q,use_rows=None):
    n=sum(p)
    if n==1: return F(0)
    P=[0]*(q+1); s=0
    for w in range(1,q):
        s+=p[w-1]; P[w]=s
    if use_rows is None: use_rows=range(2,q+1)
    etas={}; vals={F(0),F(1)}
    for r in use_rows:
        if r>q: continue
        W=q+1-r
        Br=comb(n+r-2,r)
        for w in range(1,W+1):
            e=F(comb(P[w]+r-2,r),Br)
            etas[(r,w)]=e; vals.add(e)
    sv=sorted(vals)
    total=F(0)
    for i in range(len(sv)-1):
        lo,hi=sv[i],sv[i+1]
        if hi==lo: continue
        th=hi
        cap=[0]*(q+1)
        for r in use_rows:
            if r>q: continue
            W=q+1-r
            wr=W+1
            for w in range(1,W+1):
                if etas[(r,w)]>=th:
                    wr=w; break
            cap[r]=W-wr+1
        kmax=1
        for k in range(2,q+1):
            ok=True
            for r in range(2,k+1):
                if r in use_rows and k-r+1>cap[r]:
                    ok=False; break
            if ok: kmax=k
        m=min(Bterm(q,n,k) for k in range(1,kmax+1))
        total+=(hi-lo)*m
    return total

def Lp_fun(p):
    return sum((j-1)*p[j-1] for j in range(1,len(p)+1))

if __name__=='__main__':
    for q in [10,11,12]:
        for n in range(3,6):
            t0=time.time()
            best=None; bestp=None; best_non=None; bestp_non=None
            cnt=0; strict=0
            for p in profiles(n,q):
                Lp=Lp_fun(p)
                If=band_integral(p,q)
                val=If-n*Lp
                assert val>=Rfun(q,n)
                cnt+=1
                if best is None or val<best:
                    best=val; bestp=p
                if p[0]<n:
                    if best_non is None or val<best_non:
                        best_non=val; bestp_non=p
            print(f"q={q} n={n} profiles={cnt} B={Bfun(q,n)} R={Rfun(q,n)} min_I={best} at {bestp} | min_non={best_non} at {bestp_non}  ({time.time()-t0:.1f}s)", flush=True)

#!/usr/bin/env python3
"""Test threshold-integral lower bound with full Macaulay caps:
L(profile)=n(n-1)(q-1)-n Lp + integral_0^1 min_{k: theta<=gamma_k} B_q^(k) dtheta,
gamma_k = C(P_{q-k+1}+k-2,k)/C(n+k-2,k) (k>=2), gamma_1=1.
Uses exact Fractions. Checks L(profile) >= B_q(n).
"""
from math import comb
from fractions import Fraction as F
import sys,time

def Bfun(q,n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))
def Bterm(q,n,k): return (q-k)*(n*n-comb(n+k-1,k))

def formula(q,p):
    n=sum(p)
    Lp=sum((j-1)*p[j-1] for j in range(1,q))
    # prefix P_w
    P=[0]*(q+1); s=0
    for w in range(1,q):
        s+=p[w-1]; P[w]=s
    gs=[]
    gs.append((F(1),1))
    for k in range(2,q+1):
        w=q-k+1
        num=comb(P[w]+k-2,k) if P[w]+k-2>=k else 0
        den=comb(n+k-2,k)
        gs.append((F(num,den),k))
    bps=sorted(set([F(0),F(1)]+[g for g,k in gs]))
    # sort gammas descending and sweep theta from 1 down to 0: maintain min B of k with gamma>=theta
    integ=F(0)
    for a,b in zip(bps,bps[1:]):
        # on (a,b), feasible k with gamma>=b? Since gamma values are breakpoints, for theta in (a,b), gamma>=theta iff gamma>=b
        feas=[k for g,k in gs if g>=b]
        mn=min(Bterm(q,n,k) for k in feas)
        integ += (b-a)*mn
    return integ - n*Lp

def profiles(n,q):
    parts=q-1
    def rec(i,rem):
        if i==parts: yield (rem,); return
        for v in range(rem+1):
            for t in rec(i+1,rem-v): yield (v,)+t
    for p1 in range(1,n+1):
        for rest in rec(1,n-p1): yield (p1,)+rest

if __name__=='__main__':
    for q in range(5,11):
        t=time.time(); worst=None; bad=0; tot=0
        nmax=int(sys.argv[1]) if len(sys.argv)>1 else min(q,8)
        for n in range(2,nmax+1):
            b=Bfun(q,n)
            for p in profiles(n,q):
                tot+=1
                val=formula(q,list(p))
                m=val-b
                if m<0: bad+=1; print('BAD',q,n,p,val,b,m,flush=True)
                if worst is None or m<worst[0]: worst=(m,q,n,p,val,b)
        print(f'q={q} profiles={tot} bad={bad} worst={worst} time={time.time()-t:.1f}s',flush=True)

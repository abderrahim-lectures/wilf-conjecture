#!/usr/bin/env python3
"""General-q base relaxation model allowing p_{q-1}>0.
Reconstructed from results/depth9-all-profiles.md section 2.1 formulas.
p is tuple length q-1: p_1,...,p_{q-1}, sum n.
"""
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement

def ffloor(x): return x.numerator // x.denominator
def fceil(x): return -((-x.numerator) // x.denominator)
def Phi(q,n): return n*n-comb(n+q-2,q-1)
def Kfun(q,n): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n

def BPs(q): return sorted(set(F(a,b) for b in range(1,q) for a in range(b+1)))
def cell_list(q):
    bps=BPs(q); out=[]
    for i in range(len(bps)-1):
        a,b=bps[i],bps[i+1]; out.append((a,a,False)); out.append((a,b,True))
    return out

def build_all(p,lam,mu,is_open,q):
    p=tuple(p); n=sum(p)
    assert len(p)==q-1 and n>=1 and p[0]>=1
    Lp=sum((j-1)*p[j-1] for j in range(1,q))
    b={}
    b[1]=p[0]-1
    for j in range(2,q): b[j]=p[j-1]
    b={j:v for j,v in b.items() if v>0}
    supports=sorted(b)
    types=[]
    maxr=q
    for r in range(2,maxr+1):
        for cu in combinations_with_replacement(supports,r):
            cnt={}
            for u in cu: cnt[u]=cnt.get(u,0)+1
            cap=1
            for u,k in cnt.items(): cap*=comb(b[u]+k-1,k)
            n1=cnt.get(1,0); S=sum(cu); c1=n1-r+1
            if c1>=0: tmin=S+ffloor(F(c1)*lam)
            else: tmin=S+ffloor(F(c1)*mu)
            tmax=S+fceil(F(r)-F(r-1)*lam)-1
            lo=max(r,tmin,2); hi=min(q,tmax)
            if lo<=hi:
                types.append((r,tuple(sorted(cnt.items())),cap,S,lo,hi))
    vars_=[]
    for ti,T in enumerate(types):
        for j in range(T[4],T[5]+1): vars_.append((ti,j))
    N=len(vars_)
    if is_open:
        extra=F(1) if lam==0 else F(1,lam.denominator)
    else: extra=F(0)
    const=F(Kfun(q,n))-n*Lp+lam*n+extra
    cvec=[F(n*(q-j)-q)+lam for (ti,j) in vars_]
    rows=[]
    def add(d,ub):
        dd={i:F(v) for i,v in d.items() if v!=0}
        if dd: rows.append((dd,F(ub)))
    bytype={}
    for i,(ti,j) in enumerate(vars_): bytype.setdefault(ti,[]).append(i)
    for ti,T in enumerate(types):
        if ti in bytype: add({i:1 for i in bytype[ti]},T[2])
    byr={}
    for i,(ti,j) in enumerate(vars_): byr.setdefault(types[ti][0],[]).append(i)
    for r in range(2,q+1):
        if r in byr: add({i:1 for i in byr[r]},comb(n+r-2,r))
    pfull={j:p[j-1] for j in range(1,q)} # j=1..q-1
    def h1(w): return sum(pfull.get(j,0) for j in range(1,min(w,q-1)+1))-1
    Hcache={}
    for w in range(1,q+1):
        for r in range(2,q+1):
            Hcache[(r,w)]={i:1 for i,(ti,j) in enumerate(vars_) if types[ti][0]==r and r<=j<=min(q,r+w-1)}
    for w in range(1,q+1):
        H1=h1(w)
        for r in range(2,q+1):
            cur=Hcache[(r,w)]
            if r==2:
                if cur: add({i:2*v for i,v in cur.items()},(H1+1)*H1)
            else:
                prev=Hcache[(r-1,w)]
                e={}
                for i,v in cur.items(): e[i]=e.get(i,0)+r*v
                for i,v in prev.items(): e[i]=e.get(i,0)-(H1+r-1)*v
                add(e,0)
    return dict(const=const,c=cvec,rows=rows,N=N,vars=vars_,types=types,n=n,p=p,lam=lam,mu=mu,is_open=is_open,Lp=Lp,b=b)

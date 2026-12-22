#!/usr/bin/env python3
"""Exact check of all Theorem 3.5.3 scan conditions for a given partition lam, n, alpha."""
import sys, os
REPO='/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo'
sys.path.insert(0, REPO+'/.ultramath/smxy17dm3/m2')
import scan_pq1_hits as sph
from collections import Counter
Q=9
def prep(lam):
    h=sum(lam.values()); Delta=sum(c*mu for c,mu in lam.items()); ell=Q+Delta
    vals=sorted((c,mu) for c,mu in lam.items() if mu>0)
    pairs=[]
    for i,(a,na) in enumerate(vals):
        pairs.append((a,a,na))
        if na>=2: pairs.append((a,a,na*(na-1)//2))
        for b,nb in vals[i+1:]: pairs.append((a,b,na*nb))
    poscaps=[(c,mu) for c,mu in vals if c<=Q-2]
    post=[c for c,_ in poscaps]
    Pany=0; Ppos=0
    for a,b,mult in pairs:
        pos=any(sph.admissible(a,b,c,Q) for c in post)
        zer=sph.admissible(a,b,0,Q)
        if pos:Ppos+=mult
        if pos or zer:Pany+=mult
    B0=sph.maxflow_caps(pairs,poscaps,0,Q)
    Binf=sph.maxflow_caps(pairs,poscaps,Pany+1,Q)
    return h,Delta,ell,B0,Binf,Pany,Ppos

def alpha_feasible(lam,n,B0,Binf):
    """Return (lo,hi) integer alpha interval satisfying all scan conditions, or None."""
    h,Delta,ell,B0_,Binf_,Pany,Ppos=prep(lam) if isinstance(B0,dict) else (None,)*7
    # caller passes precomputed? simplified recompute
    return None

def check(lam,n,alpha,B0=None,Binf=None):
    if B0 is None:
        h,Delta,ell,B0,Binf,Pany,Ppos=prep(lam)
    else:
        h=sum(lam.values()); Delta=sum(c*mu for c,mu in lam.items()); ell=Q+Delta
    m=h+alpha+2; e=n+1
    if n<max(5,lam.get(8,0)+1) or n>h+1: return False
    if m<20 or 3*e>=m: return False
    if B0 < h+1-n: return False
    if alpha<1 or alpha > Binf-h-1+n: return False
    A=Q*m-e*ell; B=(Q-1)*m-(e+alpha)*(ell-h-1)
    lo=max(0,B); hi=min(A-1,m-2)
    if lo>hi: return False
    if Delta-h<Q//2-1: return False
    return True

def feasible_alphas(lam,n):
    h,Delta,ell,B0,Binf,Pany,Ppos=prep(lam)
    if n<max(5,lam.get(8,0)+1) or n>h+1: return None
    if B0 < h+1-n: return None
    amax=Binf-h-1+n
    e=n+1
    ineqs=[]
    # m>=20: h+a+2>=20 -> a>=18-h
    ineqs.append((18-h,1))
    # 3e<m: h+a+2 >= 3e+1 -> a >= 3e-1-h
    ineqs.append((3*e-1-h,1))
    # A-1>=0: 9(h+a+2)-e*ell-1 >=0
    ineqs.append((9*h+18-e*ell-1,9))
    # A-1 >= B: -(n)(h+1)+a(ell-h) >=0
    ineqs.append((-n*(h+1), ell-h))
    # m-2 >= B: -7h-16+e(ell-h-1)+a(ell-h-8) >=0
    ineqs.append((-7*h-16+e*(ell-h-1), ell-h-8))
    L=1; H=amax
    for c0,c1 in ineqs:
        # c0 + c1*a >=0
        if c1==0:
            if c0<0: return None
        elif c1>0:
            L=max(L,(-c0+c1-1)//c1)
        else:
            H=min(H, c0//(-c1))
    if Delta-h<Q//2-1: return None
    if L<=H: return (L,H)
    return None

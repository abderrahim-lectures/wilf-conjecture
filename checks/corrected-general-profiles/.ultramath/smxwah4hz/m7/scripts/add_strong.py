#!/usr/bin/env python3
"""Unconditional linear additive-combinatorial inequalities for the q=9 model."""
from math import comb
from fractions import Fraction as F
from itertools import combinations_with_replacement

def ffloor(x): return x.numerator // x.denominator
def fceil(x): return -((-x.numerator) // x.denominator)

def bv_of(model):
    bv={}
    for i,(ti,jj) in enumerate(model['vars']):
        r=model['types'][ti][0]; bv.setdefault((r,jj),[]).append(i)
    return bv

def level_window_levels(us, h1, lam, mu, q=9):
    """Window [L,R] for sum of primitive elements at levels us (h1 of them =1).
    Uses x>=um-rho, x>=m+1 for u=1; x<=(u+1)m-rho-1; rho/m in [lam,mu] (closed or open)."""
    k=len(us); U=sum(us)
    # lower: sum+rho >= U m - (k-h1-1)*rho + h1  (if h1=k, coefficient -1 -> U m + rho + k)
    coef = k - h1 - 1
    if coef <= 0:
        # coefficient of rho is -coef >=0 : >= U m + (positive)
        L = U
    else:
        # >= U m - coef*rho + h1 >= (U - coef*mu) m + h1 ; safe floor
        L = ffloor(F(U) - coef*mu)
    # upper: sum+rho <= (U+k)m - (k-1)rho - k <= (U+k-(k-1)*lam)m - k
    R = fceil(F(U+k) - F(k-1)*lam) - 1
    return max(k, L), min(q, R)

def add_strong_rows(model, q=9):
    rows=[]; n=model['n']; b=model['b']; bv=bv_of(model)
    lam=model['lam']; mu=model['mu']
    # 1. fixed-primitive k-sumsets: multisets of primitive levels
    prim_levels=sorted(b)
    for k in range(2,q+1):
        Bk=comb(n+k-2,k)
        for us in combinations_with_replacement(prim_levels,k):
            h1=sum(1 for u in us if u==1)
            L,R=level_window_levels(us,h1,lam,mu,q)
            # sumset size >= sum b[u] - (k-1)
            size=sum(b[u] for u in us)-(k-1)
            d={}
            for j in range(k,q+1):
                if not (L<=j<=R):
                    for i in bv.get((k,j),[]): d[i]=d.get(i,0)+1
            # size + d.x <= Bk  -> d.x <= Bk-size
            if d or size>Bk:
                rows.append((d,F(Bk-size)))
    # 2. one fixed primitive + one variable stratum: beta_{v,s} + excluded beta_{t,j} <= B_t
    # Fix one actual element of B_u (u primitive); sums with A_{v,s}.
    for u in prim_levels:
        for s in range(2,q+1):
            for v in range(s,q+1):
                if (s,v) not in bv: continue
                t=s+1
                if t>q: continue
                Bt=comb(n+t-2,t)
                h1=1 if u==1 else 0
                # exact window with one primitive level u and variable level v (not level1 since s>=2)
                # sum+rho >= (u+v)m - rho + (1+rho if u==1 else 0)
                if u==1: L=u+v
                else: L=ffloor(F(u+v)-mu)
                R=fceil(F(u+v+2)-lam)-1
                L=max(t,L); R=min(q,R)
                d={i:1 for i in bv[(s,v)]}
                for j in range(t,q+1):
                    if not (L<=j<=R):
                        for i in bv.get((t,j),[]): d[i]=d.get(i,0)+1
                rows.append((d,F(Bt)))
    # 3. m copies of same variable stratum: m*beta + sum excluded beta_{mr,j} <= B_{mr}+(m-1)
    for s in range(2,q+1):
        for v in range(s,q+1):
            if (s,v) not in bv: continue
            for mm in range(2,q//s+1):
                t=mm*s
                Bt=comb(n+t-2,t)
                # U=m copies of level v
                U=mm*v
                # lower sum+rho >= U m -(mm-1)rho > (U-(mm-1)mu)m
                L=ffloor(F(U)-F(mm-1)*mu)
                R=fceil(F(U+mm)-F(mm-1)*lam)-1
                L=max(t,L); R=min(q,R)
                d={i:mm for i in bv[(s,v)]}
                for j in range(t,q+1):
                    if not (L<=j<=R):
                        for i in bv.get((t,j),[]): d[i]=d.get(i,0)+1
                rows.append((d,F(Bt+(mm-1))))
    # 4. fixed primitive multiset + one variable stratum (k-1 fixed primitives)
    # For each multiset of k-1 primitives (k>=2) and variable stratum (s,v), t=s+k-1<=q
    for kk in range(2,q):  # number of fixed primitives
        for us in combinations_with_replacement(prim_levels,kk):
            tbase=kk
            for s in range(2,q+1):
                t=tbase+s
                if t>q: break
                for v in range(s,q+1):
                    if (s,v) not in bv: continue
                    Bt=comb(n+t-2,t)
                    # window for sum us + level v
                    # lower: sum_prim+rho >= U m -(kk-h1-1)rho + h1 ; plus variable x>= vm-rho
                    # total sum+rho >= (U+v)m - (kk-h1)rho + h1
                    h1=sum(1 for u in us if u==1); U=sum(us)+v
                    coef=kk-h1
                    if coef==0: L=U
                    else: L=ffloor(F(U)-F(coef)*mu)
                    R=fceil(F(U+t)-F(t-1)*lam)-1
                    L=max(t,L); R=min(q,R)
                    d={i:1 for i in bv[(s,v)]}
                    for j in range(t,q+1):
                        if not (L<=j<=R):
                            for i in bv.get((t,j),[]): d[i]=d.get(i,0)+1
                    rows.append((d,F(Bt)))
    # dedupe rows (same dict, keep tightest rhs)
    best={}
    for d,ub in rows:
        key=tuple(sorted(d.items()))
        if key not in best or ub<best[key]: best[key]=ub
    return [(dict(k),v) for k,v in best.items()]

def add_scaled_rows(model, q=9):
    """m copies of one variable stratum + fixed primitive multiset:
       m*beta_{v,s} + sum excluded beta_{t,j} <= B_t + (m-1), unconditional."""
    rows=[]; n=model['n']; b=model['b']; bv=bv_of(model)
    lam=model['lam']; mu=model['mu']; prim_levels=sorted(b)
    for s in range(2,q+1):
        for v in range(s,q+1):
            if (s,v) not in bv: continue
            for mm in range(1,q//s+1):
                tbase=mm*s
                if tbase>q: break
                # k0 fixed primitives, 0<=k0<=q-tbase
                for k0 in range(0,q-tbase+1):
                    # multisets of k0 primitives; for k0=0 one empty tuple
                    iterable=[()] if k0==0 else combinations_with_replacement(prim_levels,k0)
                    for us in iterable:
                        t=tbase+k0
                        Bt=comb(n+t-2,t)
                        # sources: mm copies of level v (non-level1) + primitives us
                        h1=sum(1 for u in us if u==1)
                        k=mm+k0; U=mm*v+sum(us)
                        coef=k-h1-1
                        if coef<=0: Lwin=U
                        else: Lwin=ffloor(F(U)-F(coef)*mu)
                        Rwin=fceil(F(U+k)-F(k-1)*lam)-1
                        Lwin=max(t,Lwin); Rwin=min(q,Rwin)
                        d={i:mm for i in bv[(s,v)]}
                        for j in range(t,q+1):
                            if not (Lwin<=j<=Rwin):
                                for i in bv.get((t,j),[]): d[i]=d.get(i,0)+1
                        rows.append((d,F(Bt+(mm-1))))
    return rows

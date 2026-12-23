#!/usr/bin/env python3
"""Exact per-target-level potential-pair capacity upper bounds (q=9)."""
def prod(x,y): return x*y if x>0 and y>0 else 0
def rep(x): return x*(x+1)//2 if x>0 else 0

def geom_caps(m, rho):
    rstar=m-1-rho
    A_lo=sum(rstar-2*a+1 for a in range(1,rstar//2+1))
    A_tot=rstar*(rstar+1)//2
    A_hi=A_tot-A_lo
    # LL pairs r<=s in [1,rstar] with r+s==m (t=0)
    # r + s = m, 1<=r<=s<=rstar
    lo=max(1, m-rstar); hi=min(rstar, m//2)
    LL_diag=max(0, hi-lo+1) if 2*rstar>=m else 0
    # LH t=0: r in [1,rstar], s=m-r in [rstar+1,m-1]
    # s>=rstar+1 => r<=m-rstar-1=rho; s<=m-1 => r>=1; r<=rstar
    LH_diag=min(rstar,rho)
    LH_tot=rstar*rho
    T=2*rho+2-m
    B_lo=sum(rho+2-2*a for a in range(1,(rho+1)//2+1)) if rho>0 else 0
    B_tot=rho*(rho+1)//2
    B_hi=B_tot-B_lo
    HH10_0=0
    if T>=2:
        # a<=b<=rho, a+b=T, a>=1
        alo=max(1,T-rho); ahi=min(rho,T//2)
        if ahi>=alo: HH10_0=ahi-alo+1
    return dict(A_lo=A_lo, A_hi=A_hi, A_hi_nz=A_hi-LL_diag, LL_diag=LL_diag,
                LH_tot=LH_tot, LH_nz=LH_tot-LH_diag, LH_diag=LH_diag,
                B_lo=B_lo, B_hi=B_hi, B_lo_nz=B_lo-HH10_0, HH10_0=HH10_0)

def pair_caps_by_target(n, h, m, rho, gc=None):
    """Return list P[v] upper bound on #potential pairs targeting level v (1..9)."""
    if gc is None: gc=geom_caps(m,rho)
    q=9
    l=[n.get(u,0)-h.get(u,0) for u in range(q+1)]
    hh=[h.get(u,0) for u in range(q+1)]
    rawLL=[0]*(2*q+1)
    rawLH=[0]*(2*q+1)
    rawHH=[0]*(2*q+1)
    for u in range(1,q+1):
        rawLL[2*u]+=rep(l[u]); rawHH[2*u]+=rep(hh[u])
        for v in range(u+1,q+1):
            rawLL[u+v]+=prod(l[u],l[v]); rawHH[u+v]+=prod(hh[u],hh[v])
        for w in range(1,q+1):
            rawLH[u+w]+=prod(l[u],hh[w])
    A_lo=gc['A_lo']; A_hi_nz=gc['A_hi_nz']; LH_nz=gc['LH_nz']; B_lo_nz=gc['B_lo_nz']; B_hi=gc['B_hi']
    P=[0]*(q+1)
    for w in range(1,q+1):
        s1=w-1; s3=w+1
        val = min(rawLL[w],A_lo) + (min(rawLL[s1],A_hi_nz) if s1>=1 else 0)
        val += min(rawLH[w],LH_nz)
        if s3<=2*q: val += min(rawHH[s3],B_lo_nz)
        val += min(rawHH[w],B_hi)
        P[w]=val
    return P

def primcap_ok_for_h(n,h,m,rho,gc,aq,rem,need_detail=False):
    P=pair_caps_by_target(n,h,m,rho,gc)
    if P[9] < aq:
        return (False,('P9',P[9],aq)) if need_detail else False
    need=0; det=[]
    for v in range(2,9):
        d=n[v]-P[v]
        if d>0: need+=d; det.append((v,n[v],P[v]))
    ok=need<=rem
    if need_detail: return ok,('need',need,rem,det)
    return ok

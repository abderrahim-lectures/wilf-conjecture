#!/usr/bin/env python3
"""Exact target-region + target-level potential-pair capacity upper bounds (q=9)."""
from functools import lru_cache

def prod(x,y): return x*y if x>0 and y>0 else 0
def rep(x): return x*(x+1)//2 if x>0 else 0

@lru_cache(maxsize=None)
def geom_caps_split(m, rho):
    rstar=m-1-rho
    c=dict(LL0_L=0, LL1_H=0, LL1_0=0, LL1_L=0,
           LH_H=0, LH_0=0, LH_L=0,
           HH1_H=0, HH1_0=0, HH1_L=0, HH0_H=0)
    # use kappa exact via region logic to avoid circular import
    for r in range(1,m):
        for s in range(r,m):
            t=(r+s)%m
            # classify
            if r<=rstar and s<=rstar:
                if r+s<=rstar:
                    # LL0, t=r+s in L nonzero
                    assert t!=0 and t<=rstar
                    c['LL0_L']+=1
                else:
                    if t==0: c['LL1_0']+=1
                    elif r+s<m: c['LL1_H']+=1; assert t>rstar
                    else: c['LL1_L']+=1; assert t<=rstar
            elif r>rstar and s>rstar:
                a=r-rstar; b=s-rstar
                if a+b<=rho+1:
                    if t==0: c['HH1_0']+=1
                    elif r+s<m: c['HH1_H']+=1; assert t>rstar
                    else: c['HH1_L']+=1; assert t<=rstar
                else:
                    assert t!=0 and t>rstar
                    c['HH0_H']+=1
            else:
                # one L one H; since r<=s, r in L, s in H
                assert r<=rstar and s>rstar
                if t==0: c['LH_0']+=1
                elif r+s<m: c['LH_H']+=1; assert t>rstar
                else: c['LH_L']+=1; assert t<=rstar
    return c

def geom_caps_flat(m,rho):
    c=geom_caps_split(m,rho)
    return dict(A_lo=c['LL0_L'],
                LL_hi_mid=c['LL1_H'], LL_hi_wrap=c['LL1_L'], LL_diag=c['LL1_0'],
                LH_mid=c['LH_H'], LH_wrap=c['LH_L'], LH_diag=c['LH_0'],
                HH10_H=c['HH1_H'], HH10_L=c['HH1_L'], HH10_0=c['HH1_0'],
                B_hi=c['HH0_H'])

def pair_caps_split_by_target(n,h,m,rho,gc=None):
    """Return (PL, PH) lists length q+1 with upper bounds on potential pairs
    targeting level v in L resp. H."""
    if gc is None: gc=geom_caps_split(m,rho)
    q=9
    l=[n.get(u,0)-h.get(u,0) for u in range(q+1)]
    hh=[h.get(u,0) for u in range(q+1)]
    rawLL=[0]*(2*q+1); rawLH=[0]*(2*q+1); rawHH=[0]*(2*q+1)
    for u in range(1,q+1):
        rawLL[2*u]+=rep(l[u]); rawHH[2*u]+=rep(hh[u])
        for v in range(u+1,q+1):
            rawLL[u+v]+=prod(l[u],l[v]); rawHH[u+v]+=prod(hh[u],hh[v])
        for w in range(1,q+1):
            rawLH[u+w]+=prod(l[u],hh[w])
    PL=[0]*(q+1); PH=[0]*(q+1)
    for w in range(1,q+1):
        s1=w-1; s3=w+1
        # L target:
        PL[w]=(min(rawLL[w],gc['LL0_L'])
               + (min(rawLL[s1],gc['LL1_L']) if s1>=1 else 0)
               + min(rawLH[w],gc['LH_L'])
               + (min(rawHH[s3],gc['HH1_L']) if s3<=2*q else 0))
        # H target:
        PH[w]=((min(rawLL[s1],gc['LL1_H']) if s1>=1 else 0)
               + min(rawLH[w],gc['LH_H'])
               + (min(rawHH[s3],gc['HH1_H']) if s3<=2*q else 0)
               + min(rawHH[w],gc['HH0_H']))
    return PL,PH

def primcap_split_ok_for_h(n,h,m,rho,gc,gcs,aq,rem,need_detail=False):
    """Combined total+region potential-pair capacity primitive lower bound.
    gc = primcap_lib.geom_caps(m,rho), gcs = geom_caps_split(m,rho)."""
    from primcap_lib import pair_caps_by_target
    P=pair_caps_by_target(n,h,m,rho,gc)
    PL,PH=pair_caps_split_by_target(n,h,m,rho,gcs)
    n9=n[9]; h9=h.get(9,0); l9=n9-h9
    if l9<1 or h9<0:
        return (False,('l9',l9,h9)) if need_detail else False
    # primitive at level9 is unique: in L or in H; require region caps and total cap
    ok9 = ((PL[9] >= l9-1 and PH[9] >= h9 and P[9] >= aq)
           or (h9>=1 and PL[9] >= l9 and PH[9] >= h9-1 and P[9] >= aq))
    if not ok9:
        return (False,('R1',PL[9],PH[9],P[9],l9,h9)) if need_detail else False
    need=0; det=[]
    for v in range(2,9):
        lv=n[v]-h.get(v,0)
        hv=h.get(v,0)
        cov=min(P[v], min(lv,PL[v])+min(hv,PH[v]))
        d=n[v]-cov
        if d:
            need+=d; det.append((v,lv,PL[v],hv,PH[v],P[v],d))
    ok=need<=rem
    if need_detail: return ok,('need',need,rem,det)
    return ok

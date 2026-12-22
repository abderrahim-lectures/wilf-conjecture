#!/usr/bin/env python3
"""Exact numerical semigroup / ideal invariants for Easy-axiom IV member m2.
All integer arithmetic.
"""
from itertools import product

def kunz_valid(k):
    # k tuple length m, k[0]=0
    m=len(k)
    for a in range(1,m):
        ka=k[a]
        for b in range(a,m):
            s=a+b
            if s>=m:
                r=s-m; extra=1
            else:
                r=s; extra=0
            if r==0:
                continue
            if k[r] > ka + k[b] + extra:
                return False
    return True

def semigroup_data(k):
    """Return dict of invariants from valid Kunz vector k (tuple length m, k[0]=0)."""
    m=len(k)
    q=max(k[1:])
    rstar=max(r for r in range(1,m) if k[r]==q)
    rho=m-1-rstar
    c=q*m-rho
    w=[k[i]*m+i for i in range(m)]
    maxw=max(w)
    assert maxw==c+m-1, (maxw,c+m-1)
    # Exact decomposability test for nonzero Apéry elements.
    # If w_r = x_1 + ... + x_t with t>=2 and x_i in S^*, reducing each x_i
    # modulo m gives w_r = sum_i w_{a_i} + Q*m.  Q>=1 would imply
    # w_r - m in S, contradicting w_r in Ap(S,m).  Hence Q=0 and every
    # x_i is itself a nonzero Apéry element.  If t>=3, grouping two terms
    # and replacing their sum by its Apéry representative stays <= w_r;
    # equality would force w_r-m in S, so strict inequality is impossible;
    # thus a two-term equality w_r = w_a + w_b always exists.  Conversely
    # any such equality is a decomposition.  Therefore testing all pairs of
    # nonzero Apéry elements is exact (no monotonicity assumption on w_r).
    nonzero=[w[i] for i in range(1,m)]
    comp=0
    for i in range(1,m):
        wi=w[i]
        found=False
        for a in range(m-1):
            wa=nonzero[a]
            if wa>=wi:
                continue
            for b in range(m-1):
                if wa + nonzero[b] == wi:
                    found=True
                    break
            if found:
                break
        if found:
            comp+=1
    e=m-comp
    # ell = |S cap [0,c)| from Apéry arithmetic
    ell=0
    for wi in w:
        if wi < c:
            ell += (c-1-wi)//m + 1
    # c=sum? sanity
    W=e*ell-c
    return dict(m=m,q=q,rstar=rstar,rho=rho,c=c,w=w,maxw=maxw,comp=comp,s=comp,
                e=e,ell=ell,W=W)

def ap_ideal_data(sd, lam):
    """Given lam tuple length m (lam[0]>=1, lam[i]>=0 if closure valid), compute ideal invariants.
    e_i = w_i + lam_i*m.
    """
    m=sd['m']; w=sd['w']; ell=sd['ell']; e=sd['e']; c=sd['c']; W=sd['W']; maxw=sd['maxw']
    lam=tuple(lam)
    if len(lam)!=m or lam[0]<1 or any(x<0 for x in lam):
        raise ValueError('bad lambda')
    ec=[w[i]+lam[i]*m for i in range(m)]
    # closure E+S subset E: ec[i]+w[j] >= ec[(i+j)%m]
    for i in range(m):
        ei=ec[i]
        for j in range(1,m):
            r=(i+j)%m
            if ei+w[j] < ec[r]:
                return None
    delta=sum(lam)
    maxe=max(ec)
    alpha=max(0,maxe-maxw)
    eta=ell+alpha-delta
    # minimal ideal generators among ec[i]
    # ec[i] reducible iff exists a in 1..m-1: ec[i]-w[a] >= ec[(i-a)%m]
    r=0
    minimal=[]
    for i in range(m):
        red=False
        for a in range(1,m):
            val=ec[i]-w[a]
            if val>=0 and val>=ec[(i-a)%m]:
                red=True; break
        if not red:
            r+=1; minimal.append(i)
    if r==0:
        return None
    slack=2*r*ell+2*(e+r-1)*alpha+2*W-(e+r)*delta
    eta2=ell+alpha-delta
    slack2=(e+r)*(ell+eta)-2*c+(e+r-2)*alpha
    assert slack==slack2, (slack,slack2)
    Gm=(e+r)*(ell+eta)-2*c
    Hm=(e+1)*(ell+eta)-2*c
    S4diff=slack-4*(e-1)
    return dict(r=r,delta=delta,alpha=alpha,eta=eta,slack=slack,Gm=Gm,Hm=Hm,S4diff=S4diff,
                minimal=minimal,ec=ec,maxe=maxe)

def enumerate_lambda(sd, max_extra=6, max_lam0=None):
    """Yield valid lambda with ec_i<=maxw+max_extra (so alpha<=max_extra), lam0<=max_extra perhaps."""
    m=sd['m']; w=sd['w']; maxw=sd['maxw']
    # Each lam_i bound so that w_i+lam_i*m <= maxw+max_extra
    caps=[(maxw+max_extra-w[i])//m for i in range(m)]
    if caps[0]<1: return
    if max_lam0 is not None:
        caps[0]=min(caps[0], max_lam0)
    # lam0 from1..caps0, others 0..cap
    def rec(i, arr):
        if i==m:
            yield tuple(arr); return
        lo=1 if i==0 else 0
        for v in range(lo,caps[i]+1):
            arr.append(v); yield from rec(i+1,arr); arr.pop()
    yield from rec(0,[])

def ap_ideal_from_gens(sd, gens):
    """Computes Apéry boundary of E=B+S for positive gens in S; returns ideal data via lambda."""
    m=sd['m']; w=sd['w']
    INF=10**30
    ec=[INF]*m
    # each generator b plus Apéry of S
    for b in gens:
        if b<=0: raise ValueError('generator must be positive')
        br=b%m
        for j in range(m):
            r=(br+j)%m
            val=b+w[j]
            if val<ec[r]: ec[r]=val
    if any(x==INF for x in ec):
        return None
    lam=[]
    for i in range(m):
        if (ec[i]-w[i])%m!=0 or ec[i]<w[i]:
            return None
        lam.append((ec[i]-w[i])//m)
    return ap_ideal_data(sd, tuple(lam))

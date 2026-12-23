"""Exact evaluation of S = <m, b_i> ∪ [c,∞), as used in the support-{1,2} enumerators.
Computes Apéry set w.r.t. m, levels, primitives, profile, |L|, d_q, W0, and the identity."""
import heapq
from fractions import Fraction as F
from math import gcd

def apery_with_conductor(m, gens, c):
    """Apéry set of S = <m,gens> ∪ [c,∞) w.r.t. m.
    w_r = min element of S in residue r mod m.
    Any element is either a sum of generators (< c? actually sums can exceed c) or >= c.
    So w_r = min( min sum of gens ≡ r mod m, min element >= c ≡ r mod m )."""
    INF=10**18
    d=[INF]*m; d[0]=0; pq=[(0,0)]
    allg=[m]+list(gens)
    while pq:
        v,r=heapq.heappop(pq)
        if v!=d[r]: continue
        if v>=c: continue
        for g in allg:
            nv=v+g; nr=nv%m
            if nv<d[nr]:
                d[nr]=nv; heapq.heappush(pq,(nv,nr))
    # now also conductor elements: smallest >=c with residue r
    for r in range(m):
        w = c + ((r - c) % m)
        if w < d[r]: d[r]=w
    # closure under addition should already hold since >=c absorbed
    return d

def evaluate(m, gens, Q):
    """Q is intended depth; c = Q*m - rho with rho unknown: we require c to be conductor.
    Here gens are offsets per level: caller passes actual generators; we find conductor as max Apéry - m + 1
    only valid if S=<m,gens> is cofinite (gcd 1). For [c,inf) construction, c is set by caller."""
    return None

def evaluate_c(m, gens, c):
    allg=[m]+list(gens)
    g=0
    for x in allg: g=gcd(g,x)
    if g!=1: return dict(valid=False, reason='gcd')
    X=apery_with_conductor(m, gens, c)
    # verify conductor exactly c: max(X)-m+1 == c
    if max(X)-m+1 != c:
        return dict(valid=False, reason='conductor', cond=max(X)-m+1)
    q=(c+m-1)//m; rho=q*m-c
    # primitive generators below c: P∩L
    # build isS below c
    isS=bytearray(c)
    isS[0]=1
    for x in range(c):
        if isS[x]:
            for gg in allg:
                y=x+gg
                if y<c: isS[y]=1
    # minimal generators P: m plus Apéry elements w<c that are not sum of two positive S elements
    P=[m]
    for r,w in enumerate(X):
        if w==0 or w>=c: continue
        prim=True
        for s in range(1,w):
            if isS[s] and (w-s)<c and isS[w-s]:
                prim=False; break
        if prim: P.append(w)
    # P at level q (>=c, <c+m): elements w in X with w>=c that are primitive in S
    # (they can only be at level q since c=qm-rho and w<c+m => level q)
    for r,w in enumerate(X):
        if w>=c:
            # w primitive iff no s in S∩(0,w) with w-s in S; equivalently w not in S+S
            # any decomposition uses elements < c (since both < w < c+m, and at least one < c? could both >=c if 2c<=w, but w<c+m<=2c for c>=m)
            prim=True
            for s in range(1,w):
                if s<c and isS[s] and (w-s)>=c:
                    # w-s >= c is in S
                    prim=False; break
                if s<c and isS[s] and (w-s)<c and isS[w-s]:
                    prim=False; break
            if prim: P.append(w)
    P=sorted(set(P))
    plev=[0]*(q+1)
    for pr in P:
        j=(pr+rho)//m
        plev[j]+=1
    n=sum(plev[1:q])
    # levels of Apéry
    alpha=[0]*(q+1)
    alpha[0]=1
    for r,w in enumerate(X):
        if w==0: continue
        j=(w+rho)//m
        if j<q: alpha[j]+=1
    # d_q = sum alpha_i for i<q plus alpha_q = |X_q \ P|
    pq=plev[q]
    dq=m-pq
    L=sum((q-i)*alpha[i] for i in range(q))  # i=0..q-1
    W0=n*L - q*dq + rho
    return dict(valid=True, X=X, c=c, q=q, rho=rho, plev=plev, profile=tuple(plev[1:q]), n=n,
                L=L, dq=dq, pq=pq, alpha=alpha, W0=W0, P=P, isS=isS)

def evaluate_constructed(m, gen_levels, offsets, Q):
    """gen_levels: list of levels (1 or 2) for B generators; offsets u_i (with b_i = level*m + offset).
    c = Q*m - rho is determined by rho? We choose rho = -min(offset of level-2? no).
    Actually for a given m,rho, b_i=lev*m+u_i must lie in level interval:
      level j means jm - rho <= b_i < (j+1)m - rho  <=> -rho <= u_i < m - rho.
    So caller supplies rho."""
    raise NotImplementedError

def evaluate_rho(m, rho, gen_levels, offsets, Q):
    c=Q*m-rho
    gens=[lev*m+off for lev,off in zip(gen_levels,offsets)]
    return evaluate_c(m, gens, c)

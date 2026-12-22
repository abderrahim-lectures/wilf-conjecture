"""Exact fast invariants for S = <m> U gens_below_c U [c,inf), c=q*m.
Uses numpy int64 arrays only for the min-plus step (exact integer arithmetic:
all values < 2^62)."""
import numpy as np
from itertools import combinations_with_replacement
from math import comb

def all_multiset_sums_below(gens, bound, maxsize):
    """set of all sums < bound of multisets of gens of size <= maxsize (0 incl)."""
    sums=set([0])
    # recursive DP over sizes
    cur={0}
    for r in range(1, maxsize+1):
        nxt=set()
        for s in cur:
            for g in gens:
                v=s+g
                if v < bound:
                    nxt.add(v)
        sums |= nxt
        cur = nxt
        if not cur: break
    return sums

def fast_invariants(m, gens, q):
    """gens: generators below c (excluding m). c=q*m."""
    c=q*m
    gens=sorted(set(gens))
    assert all(0<g<c for g in gens) and m<c and all(g!=m for g in gens)
    # sums < c+m (size <= q since each gen >= m, and (q+1)m = c+m)
    sums = all_multiset_sums_below([m]+gens, c+m, q)
    sums_sorted=sorted(sums)
    # w[r] = min element of S in residue r: min(sum, top(r))
    INF=np.int64(1<<62)
    w = np.full(m, INF, dtype=np.int64)
    # top(r) = c + ((r-c) % m)
    r_idx = np.arange(m, dtype=np.int64)
    top = c + ((r_idx - c) % m)
    w[:] = top
    for s in sums_sorted:
        if s >= c+m: continue
        r = s % m
        if s < w[r]: w[r] = s
    # all residues must be finite (top fills)
    # L = S cap [0,c) = sums < c (since any x<c in S iff sum of gens)
    Ls = [s for s in sums_sorted if s < c]
    ell = len(Ls)
    # Bsmall: residues with 0<w[r]<c
    Bsmall = np.nonzero((w>0)&(w<c))[0]
    # delta[r] = min_{i in Bsmall} w[i]+w[(r-i)%m]
    # (any sum of two positive S elements: both Apéry summands; if both >=c sum>=2c>top)
    delta = np.full(m, INF, dtype=np.int64)
    wstar = w.copy()
    wstar[0] = m  # least positive element of S in residue 0 is m
    Bstar = np.nonzero(wstar < c)[0]
    for i in Bstar:
        shifted = np.roll(wstar, int(i))  # shifted[j] = wstar[(j-i)%m]
        cand = int(wstar[i]) + shifted
        np.minimum(delta, cand, out=delta)
    d_q = int(np.sum(delta <= top))
    # primitives below c: elements x = w[r] < c (x>0) not in D (x >= delta[r]?)
    # x in D iff x = a+b with a,b in S*, both Apéry <c... x decomposable iff x >= delta[r]
    # (delta[r] is least element of D in residue r)
    PcapL=[0]  # 0 never primitive; we'll collect positive
    PcapL=[]
    # m is primitive
    PcapL.append(m)
    for r in range(1,m):
        x=int(w[r])
        if 0 < x < c and x < int(delta[r]):
            PcapL.append(x)
    # verify given gens are primitive and equal to the nonzero primitives below c except m
    assert sorted(set(PcapL)) == sorted(set(gens)|{m}), (sorted(set(PcapL)), sorted(set(gens)|{m}))
    n=len(PcapL)
    W0 = n*ell - q*d_q
    W = (n + (m - d_q))*ell - c   # e = n + p_q, p_q = m - d_q
    return dict(m=m,c=c,q=q,n=n,ell=ell,d_q=d_q,W0=W0,W=W,
                Lsize=ell, PcapL=sorted(PcapL), e=n+(m-d_q))

def Bq(q,n):
    return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))

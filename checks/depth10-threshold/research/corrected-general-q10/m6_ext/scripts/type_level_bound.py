#!/usr/bin/env python3
"""Elementary type/level-window lower bound for W_0-rho for general profiles.
For fixed n and multiset of primitive levels (q-1 max), enumerate level-count types
of r-multisets (r=2..q), capacity product C(b_u+m_u-1,m_u), window
[S-(r-1), S+(r-1)] intersect [r,q], and coefficient min c_j = n(q-j)-q at
max level jmax. Lower bound on W0-rho is n(n-1)(q-1)-nLp + sum c_jmax*cap.
"""
from math import comb
import sys, itertools, time

def B(q,n): return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))

def gen_types(mult):
    # mult: dict level->count of elements in B (sum=n-1)
    levels=sorted(mult)
    # generate all count vectors over levels for each r via recursion
    def rec(i, rem, counts):
        if i==len(levels):
            if rem==0:
                r=sum(counts)
                if r>=2: yield r, tuple(counts)
            return
        u=levels[i]
        for c in range(rem+1):
            yield from rec(i+1, rem-c, counts+[c])
    # total r can be 2..q (q passed via caller? generate up to sum? use maxr arg)
    # We'll inline in lb_profile

def lb_profile(q,n,levels_mult):
    # levels_mult list of (level, multiplicity b)
    Lp=sum((u-1)*b for u,b in levels_mult)
    base=n*(n-1)*(q-1)-n*Lp
    levels=[u for u,b in levels_mult]; mults=[b for u,b in levels_mult]
    # precompute capacities comb(b+c-1,c) per level
    caps=[[comb(b+c-1,c) for c in range(q+1)] for b in mults]
    total=0
    k=len(levels)
    # recursively enumerate count vectors with sum r between 2 and q
    def rec(i, cvec, S, r, cap):
        nonlocal total
        if i==k:
            if r>=2 and r<=q:
                jmin=max(r, S-(r-1)); jmax=min(q, S+(r-1))
                if jmax>=jmin:
                    # min coeff at jmax
                    cj = n*(q-jmax)-q
                    total += cap*cj
            return
        u=levels[i]; b=mults[i]
        # prune r up to q
        for c in range(0, q-r+1):
            rec(i+1, cvec+[c], S+u*c, r+c, cap*caps[i][c])
    rec(0, [], 0, 0, 1)
    return base+total

def profiles_level_mult(n,q):
    # partitions of n-1 elements into levels 1..q-1 (B has n-1 elements)
    m=n-1
    # generate multisets of m levels from 1..q-1 nondecreasing
    def rec(lo, left, cur):
        if left==0:
            yield cur; return
        for u in range(lo, q):
            yield from rec(u, left-1, cur+[u])
    for tup in rec(1,m,[]):
        from collections import Counter
        cnt=Counter(tup)
        yield tuple(sorted(cnt.items()))

def scan(q,n, verbose=True, maxprofiles=None):
    best=None; cnt=0
    for lm in profiles_level_mult(n,q):
        cnt+=1
        lb=lb_profile(q,n,lm)
        m=lb-B(q,n)
        if best is None or m<best[0]:
            best=(m,lm,lb,B(q,n))
        if maxprofiles and cnt>=maxprofiles: break
    return cnt,best

if __name__=='__main__':
    n=int(sys.argv[1]); qlo=int(sys.argv[2]); qhi=int(sys.argv[3])
    for q in range(qlo,qhi+1):
        t=time.time(); cnt,best=scan(q,n)
        print(f'n={n} q={q} profiles={cnt} time={time.time()-t:.2f} worst_margin={best[0]} levels={best[1]} lb={best[2]} B={best[3]}',flush=True)

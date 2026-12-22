"""Exact asymptotic combinatorial model for two-cluster semigroups
S = <m> U {l1*M + a : a in avals} U {l2*M + c : c in cvals} U [q*m, inf),
m = den*M,  M > den * max_offset_sum (so all fractional levels are stable).

Returns exact |L|, d_q, W_0 = n|L| - q d_q (rho=0).
"""
from itertools import combinations_with_replacement

def enum_multisets_offsets(avals, cvals, q):
    """yield (r, s, sigma) for r level-1 offsets (with replacement) and s
    level-2 offsets, r+s <= q, including (0,0,0)."""
    # precompute multiset sums by size for avals and cvals
    def sums_by_size(vals, maxs):
        res=[{0}]
        for k in range(1,maxs+1):
            s=set()
            for t in res[-1]:
                for v in vals:
                    s.add(t+v)
            res.append(s)
        return res
    A=sums_by_size(avals,q)
    C=sums_by_size(cvals,q)
    out=[]
    for r in range(q+1):
        for s in range(q+1-r):
            if not A[r] or not C[s]: continue
            for x in A[r]:
                for y in C[s]:
                    out.append((r,s,x+y))
    return out

def asym_invariants(q, den, l1, l2, avals, cvals):
    """Exact (for M large) ell, d_q, W0 of the cluster semigroup."""
    a=len(avals); b=len(cvals)
    # generate all sums (base, sigma) of generators with size<=q
    # generators: (den,0) for m ; (l1,x) x in avals ; (l2,y) y in cvals
    gens=[(den,0)]+[(l1,x) for x in avals]+[(l2,y) for y in cvals]
    # DP over multisets: sums of exactly k generators, k=0..q
    cur={(0,0)}
    allsums=set(cur)
    for k in range(1,q+1):
        nxt=set()
        for (base,sig) in cur:
            for (gb,gs) in gens:
                nxt.add((base+gb, sig+gs))
        allsums |= nxt
        cur=nxt
    # restrict to base//den <= q
    U=set()
    for (base,sig) in allsums:
        if base//den <= q:
            U.add((base,sig))
    ell=len(set((base,sig) for (base,sig) in U if base//den <= q-1))
    # d_q: distinct u = sig1+sig2 over positive pairs with base1+base2=den*q
    bybase={}
    for (base,sig) in U:
        if (base,sig)==(0,0): continue
        if base//den <= q-1:   # summands below c
            bybase.setdefault(base,set()).add(sig)
    # x in I_q: value = basesum*M + sigsum with den*q <= basesum <= den*(q+1)-1
    # (and sigsum < M so no wrap; M chosen > den*max offset sum)
    bybase2={}
    for (base,sig) in U:
        if (base,sig)==(0,0): continue
        if base//den <= q-1:
            bybase2.setdefault(base,set()).add(sig)
    us=set()
    for b1 in bybase2:
        for b2 in bybase2:
            bs=b1+b2
            if den*q <= bs <= den*(q+1)-1:
                for s1 in bybase2[b1]:
                    for s2 in bybase2[b2]:
                        us.add((bs,s1+s2))
    d_q=len(us)
    n=1+a+b
    W0=n*ell - q*d_q
    return dict(ell=ell,d_q=d_q,n=n,W0=W0)

if __name__=="__main__":
    # test graphs
    B3=[0,1,4,13,32,71,124,218,375]
    r=asym_invariants(4,9,14,22,B3[:-1],[B3[-1]])
    print("q4 model",r)
    B4=[0, 1, 5, 21, 55, 153, 368, 856, 1424, 2603, 4967]
    r=asym_invariants(5,3,4,8,B4[:-1],[B4[-1]])
    print("q5 model",r)
    B5=[0, 1, 6, 31, 108]
    r=asym_invariants(6,3,4,8,B5[:-1],[B5[-1]])
    print("q6 model",r)

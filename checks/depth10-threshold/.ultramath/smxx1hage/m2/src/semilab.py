"""Exact integer invariants of numerical semigroups from the definitions.

No floating point anywhere.  A semigroup is given by generators of the form
S = <gens> U [c, inf)  (gens positive integers, c the stated conductor).
Everything is reconstructed from the membership predicate by exact integer
computation; assertions verify the conductor and closure.
"""
from math import comb
import heapq

def representable_below(gens, bound):
    """Boolean array: r[x] True iff x is a nonnegative integer combination
    of gens (exact unbounded coin DP), for 0 <= x < bound."""
    reach = [False]*bound
    reach[0] = True
    for g in sorted(set(int(g) for g in gens if g > 0)):
        for x in range(g, bound):
            if reach[x-g]:
                reach[x] = True
    return reach

def invariants_from_gens(gens, c):
    """S = <gens> U [c, inf).  Returns exact invariants."""
    gens = sorted(set(int(g) for g in gens if g > 0))
    m = gens[0]
    assert m >= 2 and c >= 1
    bound = c + m
    reach = representable_below(gens, bound)
    for x in range(c, bound):
        reach[x] = True
    assert not reach[c-1], "c-1 is in S: conductor smaller"
    # verify closure S*+S* subset S below c+m and boundary
    S = [x for x in range(bound) if reach[x]]
    Sset = set(S)
    for a in S:
        if a == 0: continue
        for b in S:
            if a+b >= bound: break
            assert (a+b) in Sset, ("not closed", a, b, a+b)
    # Apéry wrt m: least element in each residue class
    X = [None]*m
    for x in S:
        r = x % m
        if X[r] is None:
            X[r] = x
    assert all(x is not None for x in X)
    assert max(X) == c + m - 1, (max(X), c+m-1)
    q = (c + m - 1)//m  # ceil(c/m)
    rho = q*m - c
    # primitive elements P: x in S* not in S*+S*
    P = []
    for x in S:
        if x == 0: continue
        prim = True
        for a in S:
            if a == 0: continue
            if a > x//2: break
            if (x-a) in Sset:
                prim = False
                break
        if prim:
            P.append(x)
    PcapL = [p for p in P if p < c]
    P_q = [p for p in P if c <= p < c+m]
    def level(x):
        return (x + rho)//m
    alpha = [0]*(q+1)
    for x in X:
        l = level(x)
        if l <= q-1:
            alpha[l] += 1
    Pset = set(P)
    alpha[q] = len([x for x in X if level(x)==q and x not in Pset])
    p = [0]*(q+1)
    for x in PcapL:
        p[level(x)] += 1
    p[q] = len(P_q)
    d_q = 1 + sum(alpha[1:q]) + alpha[q]
    assert d_q == m - p[q], (d_q, m, p[q])
    L = [x for x in S if x < c]
    ell = len(L)
    Lformula = sum((q-i)*alpha[i] for i in range(q))
    assert ell == Lformula, (ell, Lformula)
    n = len(PcapL)
    W0 = n*ell - q*d_q + rho
    W = len(P)*ell - c
    assert W == W0 + p[q]*(ell - q)
    return dict(m=m, c=c, q=q, rho=rho, n=n, profile=tuple(p[1:q]), p=p,
                alpha=alpha, ell=ell, d_q=d_q, L=L, P=P, PcapL=PcapL,
                P_q=P_q, X=X, W0=W0, W=W, e=len(P), gens=gens)

def Bq(q, n):
    return min((q-k)*(n*n - comb(n+k-1, k)) for k in range(1, q+1))

def Phi(q, n):
    return n*n - comb(n+q-2, q-1)

if __name__ == "__main__":
    tests = [
        ([14,36,37], 98),
        ([26,66,69], 182),
        ([80,215,216], 800),
        ([36,85,86], 396),
        ([41,103,106], 492),
        ([44,106,107], 600),
    ]
    for g,c in tests:
        inv = invariants_from_gens(g,c)
        print(g, c, "m",inv['m'],"q",inv['q'],"rho",inv['rho'],"n",inv['n'],
              "p",inv['profile'],"alpha",inv['alpha'],"|L|",inv['ell'],
              "d_q",inv['d_q'],"W0",inv['W0'],"W",inv['W'],"Bq",Bq(inv['q'],inv['n']))

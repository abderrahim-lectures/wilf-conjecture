#!/usr/bin/env python3
"""Exact exhaustive enumeration of support-{1,2} numerical semigroups.

S = <P_lower> U [c, inf) with c = q*m - rho, P_lower = {m} U {m+u : u in U1}
U {2m+u : u in U2},  U1 subset [1, r*],  U2 subset [-rho, r*],  r* = m-1-rho.
We keep configurations whose primitive set below c is exactly P_lower
(this is the "support {1,2}" condition: no primitive in levels 3..q-1).
All arithmetic is exact integer arithmetic.
"""
from math import gcd, comb


def Bq(q, n):
    return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))

def apery(m, gens, c):
    """w_r = min element of S = <gens> U [c, inf) congruent to r mod m."""
    import heapq
    dist = [c + ((r - c) % m) for r in range(m)]
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d > dist[r]:
            continue
        for g in gens:
            nr = (r + g) % m
            nd = d + g
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    return dist


def analyse(m, q, rho, U1, U2):
    """Return dict of invariants or None if not a valid support-{1,2} semigroup."""
    c = q * m - rho
    if c <= 0:
        return None
    B = sorted([m + u for u in U1] + [2 * m + u for u in U2])
    if any(b <= m for b in B) or any(b >= c for b in B):
        return None
    X = apery(m, B, c)
    if max(X) != c + m - 1:
        return None
    Xs = set(X)
    # decomposable elements of X
    D = set()
    Xnz = sorted(x for x in X if x != 0)
    for x in Xnz:
        for a in Xnz:
            if a >= x:
                break
            if (x - a) in Xs:
                D.add(x)
                break
    def lev(x):
        return (x + rho) // m
    P = [m] + [x for x in Xnz if x not in D]   # primitive set (m itself is not in X)
    if P[0] != m:
        return None
    e = len(P)
    pj = [0] * (q + 1)
    for x in P:
        j = lev(x)
        if j > q:
            return None
        pj[j] += 1
    # support {1,2} condition: no primitive at levels 3..q-1
    if any(pj[j] for j in range(3, q)):
        return None
    # also require level-1 primitives to be exactly {m} U {m+u} compatible: check
    if [x for x in P if lev(x) == 1] != [m] + [m + u for u in U1 if m + u < c]:
        return None
    alpha = [0] * (q + 1)
    alpha[0] = 1
    for x in Xnz:
        j = lev(x)
        if j <= q - 1:
            alpha[j] += 1
    Pset = set(P)
    alpha[q] = sum(1 for x in Xnz if lev(x) == q and x not in Pset)
    n = sum(pj[1:q])
    d_q = sum(alpha)
    bj = [0] * (q + 1)
    for x in D:
        bj[lev(x)] += 1
    Lcount = sum((c - 1 - x) // m + 1 for x in X if x < c)   # |S cap [0,c)|
    # |L| = #{x in X : x < c}  (every element of S cap [0,c) reduces to an Apery element < c)
    W0 = n * Lcount - q * d_q + rho
    W = e * Lcount - c
    assert Lcount == sum((q - i) * alpha[i] for i in range(q))
    assert d_q == m - pj[q]
    assert W0 == rho + n * (Lcount - q) - q * (m - e)
    return dict(m=m, q=q, rho=rho, c=c, e=e, n=n, L=Lcount, d_q=d_q, W0=W0, W=W,
                p=pj[1:q], p_q=pj[q], alpha=alpha[1:], b=bj[1:], D=m - e,
                U1=tuple(U1), U2=tuple(U2), B=tuple(B))


def run(qmax=14, mmax=16, nB=(2,), verbose=True):
    """Exhaustive enumeration over |B| = |U1|+|U2| in nB, n = |B|+1."""
    best = {}     # q -> (min W0, record)
    bestB = {}    # q -> (min (W0 - B_q(n)), record)
    bestBn = {}   # (q,n) -> (min (W0 - B_q(n)), record)
    bestW = {}    # (q, n) -> (min W0, record)
    negs = []
    count = 0
    for m in range(2, mmax + 1):
        for q in range(2, qmax + 1):
            for rho in range(0, m - 1):
                c = q * m - rho
                if c <= m:
                    continue
                rstar = m - 1 - rho
                # enumerate |B| = nB
                for nb in nB:
                    # U1 subset [1,rstar], U2 subset [-rho, rstar]; U2 nonempty (p_2>=1)
                    # build pairs by choosing U1 then U2
                    import itertools
                    for s1 in range(0, min(nb, rstar) + 1):
                        s2 = nb - s1
                        if s2 < 1 or s2 > rstar + rho + 1:
                            continue
                        for U1 in itertools.combinations(range(1, rstar + 1), s1):
                            for U2 in itertools.combinations(range(-rho, rstar + 1), s2):
                                count += 1
                                r = analyse(m, q, rho, U1, U2)
                                if r is None:
                                    continue
                                key = (q, r['n'])
                                if key not in bestW or r['W0'] < bestW[key][0]:
                                    bestW[key] = (r['W0'], r)
                                if q not in best or r['W0'] < best[q][0]:
                                    best[q] = (r['W0'], r)
                                gap = r['W0'] - Bq(q, r['n'])
                                if q not in bestB or gap < bestB[q][0]:
                                    bestB[q] = (gap, r)
                                if key not in bestBn or gap < bestBn[key][0]:
                                    bestBn[key] = (gap, r)
                                if r['W0'] < 0:
                                    negs.append(r)
    if verbose:
        print(f"configurations tried: {count}")
        print("min W0 by depth q (n = |B|+1 in %s):" % (nB,))
        for q in sorted(best):
            w, r = best[q]
            print(f"  q={q:2d}: min W0 = {w:5d}   (m={r['m']}, rho={r['rho']}, n={r['n']}, "
                  f"p={r['p']}, b={r['b']})")
        print("min (W0 - B_q(n)) by depth:")
        for q in sorted(bestB):
            gap, r = bestB[q]
            print(f"  q={q:2d}: min gap = {gap:5d}  (m={r['m']}, rho={r['rho']}, n={r['n']}, W0={r['W0']}, B_q(n)={Bq(q, r['n'])})")
        print("min gap by (q,n):")
        for key in sorted(bestBn):
            gap, r = bestBn[key]
            print(f"  q={key[0]:2d} n={key[1]}: min gap = {gap:5d}  (m={r['m']}, rho={r['rho']}, W0={r['W0']})")
        print("negative-W0 configurations found:", len(negs))
        for r in sorted(negs, key=lambda r: (r['W0'], r['q'], r['m']))[:40]:
            print(f"   q={r['q']:2d} m={r['m']:3d} rho={r['rho']:2d} n={r['n']} e={r['e']:3d} "
                  f"L={r['L']:4d} W0={r['W0']:4d} p={r['p']} b={r['b']} B={r['B']}")
    return best, bestW, negs, count

if __name__ == '__main__':
    import sys
    qmax = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    mmax = int(sys.argv[2]) if len(sys.argv) > 2 else 14
    nB = tuple(int(x) for x in sys.argv[3].split(',')) if len(sys.argv) > 3 else (2,)
    run(qmax=qmax, mmax=mmax, nB=nB)

#!/usr/bin/env python3
"""Exact checker for Remark rem:refutations of the paper
"Obstructions to counterexamples in Wilf's conjecture" (Paper 21, v4).

For a numerical semigroup S = <generators> it computes, in exact integer
arithmetic, the multiplicity m, the Apéry set X, the Frobenius number F,
the conductor c, |L|, depth q, e, t, d, delta, u and W, and checks the
claims of the remark:
  <8,15,27>:  e=3, q=7, delta=8 > 7=(e-2)q; c=53, |L|=22, t=2, W=13.
  <17,29,53>: t=2, u=5 > 4=2t; c=278, |L|=134, W=124.
  <3,11,13>:  t=2, u=1 = t-1 (sharpness of u >= t-1).
Exit 0 and prints PASS when every check holds.
"""
from collections import deque


def semigroup_membership(gens, n):
    """Return True iff n belongs to the numerical semigroup <gens>."""
    g = sorted(gens)
    if n < 0:
        return False
    seen = [False] * (n + 1)
    seen[0] = True
    for x in range(n + 1):
        if seen[x]:
            for a in g:
                if x + a <= n:
                    seen[x + a] = True
    return seen[n]


def apery(gens):
    """Apéry set X of S w.r.t. m = min(gens), as a list indexed by residue."""
    m = min(gens)
    g = sorted(gens)
    # Dijkstra on residues mod m with edge weights g
    inf = None
    dist = [inf] * m
    dist[0] = 0
    used = [False] * m
    for _ in range(m):
        u = None
        for r in range(m):
            if not used[r] and dist[r] is not None and (u is None or dist[r] < dist[u]):
                u = r
        used[u] = True
        for a in g:
            v = (u + a) % m
            nd = dist[u] + a
            if dist[v] is None or nd < dist[v]:
                dist[v] = nd
    return m, dist


def invariants(gens):
    gens = sorted(set(gens))
    m, X = apery(gens)
    F = max(X) - m
    c = F + 1
    L = [x for x in range(c) if semigroup_membership(gens, x)]
    lL = len(L)
    q = -(-c // m)
    rho = q * m - c
    # primitives: elements of S not a sum of two nonzero elements of S
    # for these 3-generated semigroups, generators are minimal
    e = len(gens)
    # pseudo-Frobenius numbers: x not in S with x + g in S for all g in gens
    PF = []
    cand = set(X)
    for x in range(m, F + m + 1):
        if x in cand:
            xp = x - m
            if xp >= 0 and not semigroup_membership(gens, xp) and all(
                semigroup_membership(gens, xp + g) for g in gens
            ):
                PF.append(xp)
    t = len(PF)
    d = c - 2 * lL
    delta = d - (t - 1)
    Xset = set(X)
    U = [x for x in X if (F + m - x) not in Xset]
    u = len(U)
    W = e * lL - c
    return dict(m=m, F=F, c=c, lL=lL, q=q, rho=rho, e=e, t=t, d=d, delta=delta, u=u, W=W)


def main():
    checks = [
        ((8, 15, 27), dict(e=3, q=7, delta=8, c=53, lL=22, t=2, W=13)),
        ((17, 29, 53), dict(t=2, u=5, c=278, lL=134, W=124)),
        ((3, 11, 13), dict(t=2, u=1)),
    ]
    for gens, expected in checks:
        inv = invariants(gens)
        for k, v in expected.items():
            assert inv[k] == v, f"<{','.join(map(str, gens))}>: {k}={inv[k]}, expected {v}"
        print(f"<{','.join(map(str, gens))}>: " + ", ".join(f"{k}={inv[k]}" for k in sorted(inv)))
    a = invariants((8, 15, 27))
    assert a["delta"] > (a["e"] - 2) * a["q"], "delta <= (e-2)q should fail at <8,15,27>"
    b = invariants((17, 29, 53))
    assert b["u"] > 2 * b["t"], "u <= 2t should fail at <17,29,53>"
    c3 = invariants((3, 11, 13))
    assert c3["u"] == c3["t"] - 1, "u >= t-1 should be sharp at <3,11,13>"
    print("PASS")


if __name__ == "__main__":
    main()

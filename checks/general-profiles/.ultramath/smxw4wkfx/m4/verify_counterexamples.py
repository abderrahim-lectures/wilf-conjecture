#!/usr/bin/env python3
"""Exact verification, from the definitions, of two new n=3 counterexamples
to the strong concentrated form W_0 - rho >= Phi_q(n).

No floating point: only Python integers.
"""
from collections import Counter
from math import comb


def invariants(m, offsets, q, rho):
    """S = <m> U {m+a : a in offsets} U [c, infinity), c=q*m-rho.
    Computes everything from raw definitions (reachability below c+m).
    """
    c = q * m - rho
    gens = [m] + [m + a for a in offsets]
    N = c + m
    reach = [False] * N
    reach[0] = True
    for z in range(N):
        if reach[z]:
            for g in gens:
                if z + g < N:
                    reach[z + g] = True
    assert not reach[c - 1], "c is not the conductor (c-1 in <gens>)"
    # S = <gens> U [c, infinity)
    for z in range(c, N):
        reach[z] = True
    # Apéry set X = Ap(S,m)
    X = [z for z in range(N) if reach[z] and (z - m < 0 or not reach[z - m])]
    assert len(X) == m
    # P ∩ L: minimal generators below c
    L_elems = [z for z in range(1, c) if reach[z]]
    P_low = []
    for z in L_elems:
        prim = True
        for u in range(m, z // 2 + 1):
            if reach[u] and reach[z - u]:
                prim = False
                break
        if prim:
            P_low.append(z)
    n = len(P_low)
    # |L|
    L = sum(1 for z in range(c) if reach[z])
    # D ∩ I_q = sums of two positive S elements in [c,c+m)
    D = set()
    for i, u in enumerate(L_elems):
        for v in L_elems[i:]:
            s = u + v
            if s >= c + m:
                break
            if s >= c:
                D.add(s)
    dq = len(D)
    W0 = n * L - q * dq + rho
    Phi = n * n - comb(n + q - 2, q - 1)
    # Apéry level multiplicities (alpha_0..alpha_q, with alpha_q = |X_q \ P|)
    levels = Counter((z + rho) // m for z in X)
    return dict(m=m, gens=gens, c=c, q=q, rho=rho, n=n, P_low=P_low,
                L=L, dq=dq, W0=W0, Phi=Phi, gap=W0 - Phi,
                gap_strong=W0 - rho - Phi, X=X, levels=dict(sorted(levels.items())))


def check(name, m, offsets, q, rho, expect_strong_negative):
    inv = invariants(m, offsets, q, rho)
    print(f"=== {name}")
    print("  m, generators =", inv['m'], inv['gens'])
    print("  c, q, rho, n =", inv['c'], inv['q'], inv['rho'], inv['n'])
    print("  P∩L =", inv['P_low'])
    print("  |L|, d_q =", inv['L'], inv['dq'])
    print("  W_0 =", inv['W0'], " Phi_q(n) =", inv['Phi'])
    print("  ordinary gap W_0 - Phi =", inv['gap'])
    print("  strong gap W_0 - rho - Phi =", inv['gap_strong'])
    print("  Apéry level multiplicities =", inv['levels'])
    assert inv['n'] == 3
    assert inv['gap_strong'] < 0 if expect_strong_negative else inv['gap_strong'] >= 0
    assert inv['gap'] > 0, "ordinary bound currently still holds on these examples"
    # verify n = |P∩L| directly and q = ceil(c/m), rho = qm-c
    assert inv['q'] == (inv['c'] + inv['m'] - 1) // inv['m']
    assert inv['rho'] == inv['q'] * inv['m'] - inv['c']
    return inv


if __name__ == "__main__":
    # New example 1: concentrated n=3, q=20, strong concentrated form FAILS by 5.
    check("concentrated n=3, q=20 (strong form violated by 5)",
          m=436, offsets=(50, 51), q=20, rho=382, expect_strong_negative=True)
    # New example 2: non-concentrated n=3, q=13, strong form FAILS by 6.
    # P∩L = {368, 382, 383}; 368 in I_1, 382,383 in I_2.
    check("non-concentrated n=3, q=13 (strong form violated by 6)",
          m=368, offsets=(14, 15), q=13, rho=354, expect_strong_negative=True)
    print("ALL EXACT CHECKS PASSED")

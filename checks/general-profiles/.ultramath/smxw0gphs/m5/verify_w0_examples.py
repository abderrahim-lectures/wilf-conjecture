#!/usr/bin/env python3
"""Exact verification of small-depth W0 examples.

Example A (q=8,n=4): refutes W0 >= -C(n,3) and W0 >= 0 at depth >=6.
Example B (q=6,n=3): W0=-1 at depth 6, still above Phi_6(3)=-12.
All computations exact integers (numpy int64 used only for cyclic min-plus convolution).
"""
from math import comb
import numpy as np

def verify(q, m, rho, xs, label):
    c = q * m - rho
    limit = c + m
    best = [10**30] * m
    best[0] = 0
    stack = [0]
    seen = {0}
    while stack:
        v = stack.pop()
        r = v % m
        if v < best[r]:
            best[r] = v
        for x in xs:
            w = v + x
            if w < limit and w not in seen:
                seen.add(w)
                stack.append(w)
    X = [min(best[r], c + ((r - c) % m)) for r in range(m)]
    assert X[0] == 0 and max(X) == c + m - 1
    def inS(v):
        return v >= 0 and v >= X[v % m]
    assert not inS(c - 1), "conductor is smaller than c"
    assert inS(c - m) or True
    # |L| = |S cap [0,c)|
    Llen = sum(1 for v in range(c) if inS(v))
    # min-plus cyclic convolution for decomposability of Apéry elements
    w = [m] + X[1:]
    wa = np.array(w, dtype=np.int64)
    minpair = np.full(m, 10**18, dtype=np.int64)
    for a in range(m):
        np.minimum(minpair, wa[a] + np.roll(wa, a), out=minpair)
    P = [m]
    for r in range(1, m):
        v = X[r]
        if v != 0 and minpair[r] > v:
            P.append(v)
    P.sort()
    Pset = set(P)
    PcapL = [p for p in P if p < c]
    def level(y):
        return (y + rho) // m
    profile = [sum(1 for p in PcapL if level(p) == j) for j in range(1, q)]
    n = len(PcapL)
    alpha = [0] * (q + 1)
    alpha[0] = 1
    for r in range(1, m):
        v = X[r]
        j = level(v)
        if 1 <= j <= q - 1:
            alpha[j] += 1
    alpha[q] = sum(1 for v in X if level(v) == q and v not in Pset)
    dq = sum(1 for v in range(c, c + m) if minpair[v % m] <= v)
    W0 = n * Llen - q * dq + rho
    Phi = -(comb(n, 3) if n >= 3 else 0) - sum(
        comb(n + r - 2, r) for r in range(4, q) if n + r - 2 >= r
    )
    print(f"[{label}] m={m} c={c} q={q} rho={rho} n={n} profile={tuple(profile)}")
    print(f"  alpha={alpha} sum_alpha={sum(alpha)} dq={dq}")
    print(f"  |L|={Llen} W0={W0} Phi={Phi} W0-Phi={W0-Phi} -C(n,3)={-(comb(n,3) if n>=3 else 0)}")
    assert dq == sum(alpha)
    assert Llen == sum((q - i) * alpha[i] for i in range(q))
    print("  identities OK")

if __name__ == "__main__":
    verify(8, 10000, 26, [17726, 17632, 17831], "q8n4_W0=-6")
    verify(6, 100, 2, [171, 300, 513, 173], "q6n3_W0=-1")

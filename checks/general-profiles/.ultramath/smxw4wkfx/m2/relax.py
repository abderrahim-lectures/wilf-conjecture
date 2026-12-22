"""Minimise G_q over the monotone-Boolean-array relaxation (Prop 4.3 polytope),
over all generator-level profiles p.

Profile p: p_1..p_{q-2} >= 0, p_{q-1} = 0, sum p_j = n; e_1 = p_1 - 1, e_j = p_j (j>=2).
A monotone Boolean array is given by cutoffs s_r (2<=r<=q), 0 <= s_r <= W_r = q+1-r,
with s_{r+1} >= min(s_r, W_{r+1}).  It gives beta_{sigma_r, r} = B_r with
sigma_r = r + s_r, when sigma_r <= q.

G = n*A_e + sum_{i=2}^{q-1}[n(q-i)-q] b_i - q b_q - q n + rho + C(n+q-2,q-1) - n^2
"""
from math import comb
import itertools
import sys


def arrays(q):
    """all feasible cutoff tuples (s_2,...,s_q)."""
    W = {r: q + 1 - r for r in range(2, q + 1)}
    out = []

    def rec(r, prev, acc):
        if r > q:
            out.append(tuple(acc))
            return
        lo = 0 if r == 2 else min(prev, W[r])
        for s in range(lo, W[r] + 1):
            acc.append(s)
            rec(r + 1, s, acc)
            acc.pop()
    rec(2, None, [])
    return out


def band_betas(q, s):
    """b_j from cutoffs s = (s_2..s_q): beta_{sigma_r,r} = B_r."""
    return {r: r + s[r - 2] for r in range(2, q + 1)}


def Grelax(q, n, p, s, rho=0):
    B = {r: comb(n + r - 2, r) for r in range(2, q + 1)}
    b = [0] * (q + 1)
    for r in range(2, q + 1):
        sig = r + s[r - 2]
        if sig <= q:
            b[sig] += B[r]
    A_e = sum((q - j) * p[j] for j in range(1, q - 1)) - (q - 1)   # e_1 = p_1 - 1
    tot = n * A_e - q * n + rho + comb(n + q - 2, q - 1) - n * n
    for i in range(2, q):
        tot += (n * (q - i) - q) * b[i]
    tot += -q * b[q]
    return tot, b


def profiles(n, q):
    """p_1..p_{q-2} >= 0 with sum = n (p_{q-1} = 0)."""
    k = q - 2

    def rec(left, idx, acc):
        if idx == k - 1:
            yield tuple(acc + [left])
            return
        for v in range(left + 1):
            yield from rec(left - v, idx + 1, acc + [v])
    for t in rec(n, 0, []):
        yield (0,) + t  # p_0 unused; entries p[1..q-2]


def scan(q, n):
    A = arrays(q)
    best = None
    bestdata = None
    for p in profiles(n, q):
        for s in A:
            g, b = Grelax(q, n, p, s)
            if best is None or g < best:
                best = g
                bestdata = (p, s, b)
    return best, bestdata, len(A)


if __name__ == "__main__":
    for q in [6, 7, 8, 9]:
        for n in range(3, q + 1):
            best, bd, na = scan(q, n)
            p, s, b = bd
            sig = [r + s[r - 2] for r in range(2, q + 1)]
            print(f"q={q} n={n}: minG_relax={best}  (#arrays={na}) profile={p} levels={sig}")

"""Concentrated monotone-band relaxation WITH the level window sigma_r <= 2r-1
(valid because an r-sum of level-1 generators has level <= sum 1 + r - 1 = 2r-1)."""
from math import comb
import sys


def arrays(q, window=True):
    W = {r: q + 1 - r for r in range(2, q + 1)}
    out = []

    def rec(r, prev, acc):
        if r > q:
            out.append(tuple(acc)); return
        lo = 0 if r == 2 else min(prev, W[r])
        hi = W[r]
        if window:
            # sigma_r = r + s_r <= 2r - 1  <=>  s_r <= r - 1
            hi = min(hi, r - 1)
        for s in range(lo, hi + 1):
            rec(r + 1, s, acc + [s])
    rec(2, None, [])
    return out


def G_conc(q, n, s):
    B = {r: comb(n + r - 2, r) for r in range(2, q + 1)}
    b = [0] * (q + 1)
    for r in range(2, q + 1):
        sig = r + s[r - 2]
        if sig <= q:
            b[sig] += B[r]
    A = (q - 1) * (n - 1) + sum((q - i) * b[i] for i in range(2, q))
    D = sum(b[2:q + 1])
    return n * A - q * D + comb(n + q - 2, q - 1) - n * n


if __name__ == "__main__":
    for q in range(5, 11):
        A_ = arrays(q, window=True)
        for n in range(3, q + 1):
            vals = sorted((G_conc(q, n, s), s) for s in A_)
            sig = [r + vals[0][1][r - 2] for r in range(2, q + 1)]
            print(f"q={q} n={n}: #arrays={len(A_)} min={vals[0][0]} at s={vals[0][1]} levels={sig}")

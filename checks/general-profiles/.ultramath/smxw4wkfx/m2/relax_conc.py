"""Min of G_q over the concentrated monotone-band (Boolean) relaxation:
n-1 generators at level 1, beta_{sigma_r,r} = B_r at levels sigma_r = r + s_r
with monotone cutoffs s_{r+1} >= min(s_r, W_{r+1}).  Exact integers."""
from math import comb
import sys


def arrays(q):
    W = {r: q + 1 - r for r in range(2, q + 1)}
    out = []

    def rec(r, prev, acc):
        if r > q:
            out.append(tuple(acc)); return
        lo = 0 if r == 2 else min(prev, W[r])
        for s in range(lo, W[r] + 1):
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
        A_ = arrays(q)
        for n in range(3, q + 1):
            vals = sorted((G_conc(q, n, s), s) for s in A_)
            Pstar = tuple([1] * (q - 1))
            print(f"q={q} n={n}: min={vals[0][0]} at s={vals[0][1]};  G(P*)={G_conc(q,n,Pstar)}")

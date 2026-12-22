#!/usr/bin/env python3
"""Type-capacity lower bound for slack S = W0 - Phi_q(n).

S >= n(n-1)(q-2) + sum_{r=2}^{q-1} B_r(n) - n L_p + rho - H(profile, alpha),
H = sum_{r=2}^{q} sum_{multisets M of size r, level-sum U(M) <= q+(r-1)*alpha}
       cap(M) * max(0, n*(U(M)-(r-1)*alpha) - q*(n-1)).
where cap(M) = prod_u C(n_u + m_u - 1, m_u), U(M) = sum u*m_u.
"""
from math import comb
from fractions import Fraction


def cap_table(nj, q):
    """DP over levels u=1..q-1: dict (r,U) -> total capacity."""
    dp = {(0, 0): 1}
    for u in range(1, q):
        nu = nj[u - 1]
        if nu == 0:
            continue
        ndp = {}
        for (r, U), v in dp.items():
            # add m copies at level u with capacity C(nu+m-1, m)
            for m in range(0, q - r + 1):
                key = (r + m, U + u * m)
                ndp[key] = ndp.get(key, 0) + v * comb(nu + m - 1, m)
        dp = ndp
    return dp


def Hval(dp, n, q, alpha):
    H = 0
    for (r, U), cap in dp.items():
        if r < 2 or r > q:
            continue
        if U > q + (r - 1) * alpha:
            continue
        t = n * (U - (r - 1) * alpha) - q * (n - 1)
        if t > 0:
            H += cap * t
    return H


def bound(n, nj, q, alpha):
    Lp = sum((j - 1) * nj[j - 1] for j in range(2, q))
    pos = n * (n - 1) * (q - 2) + sum(comb(n + r - 2, r) for r in range(2, q)) - n * Lp
    dp = cap_table(nj, q)
    return pos - Hval(dp, n, q, alpha), pos, dp


def comps(total, parts):
    if parts == 1:
        yield (total,)
        return
    for x in range(total + 1):
        for rest in comps(total - x, parts - 1):
            yield (x,) + rest


if __name__ == '__main__':
    import sys
    q = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    # test at q=7 all profiles n=3..6, alpha grid
    alphas = [Fraction(k, 12) for k in range(0, 12)] + [Fraction(11, 12), Fraction(99, 100)]
    for n in range(2, min(q, 8)):
        worst = None
        for nj in comps(n - 1, q - 1):
            for a in alphas:
                b, pos, dp = bound(n, nj, q, a)
                if worst is None or b < worst[0]:
                    worst = (b, nj, a, pos)
        print(f"q={q} n={n}: worst bound = {worst[0]} = {float(worst[0]):.2f} at nj={worst[1]} alpha={worst[2]} pos={worst[3]}", flush=True)

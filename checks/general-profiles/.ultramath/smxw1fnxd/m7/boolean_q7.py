#!/usr/bin/env python3
"""Boolean-threshold relaxation at q=7 for general profiles (corrected indexing).

Variables lambda_{r,w} = h_r^(w)/B_r(n), r=2..7, w=1..8-r (21 entries),
h_r^(w) = sum_{j=r}^{min(7,r+w-1)} beta_{j,r}, T_r = h_r^(8-r).
Constraints: lambda_{r,w} <= lambda_{r,w+1} (monotone in w),
lambda_{r,w} <= lambda_{r-1,w} (Macaulay relaxed), lambda_{1,w} = mu_w boundary.
Objective Q = sum_{r=2}^7 B_r(n) [ n * sum_{w=1}^{7-r} lambda_{r,w} - 7 lambda_{r,8-r} ].
Target slack S = 6n(n-1) - n^2 + C(n+5,6) + rho - n L_p + Q.
"""
from math import comb
from fractions import Fraction
from itertools import product

Q = 7
ENTRIES = [(r, w) for r in range(2, Q + 1) for w in range(1, Q - r + 2)]
IDX = {e: i for i, e in enumerate(ENTRIES)}
NE = len(ENTRIES)
print("entries:", len(ENTRIES), ENTRIES)


def feasible_arrays(wstar):
    res = []
    for mask in range(1 << NE):
        b = {}
        for i, (r, w) in enumerate(ENTRIES):
            b[(r, w)] = (mask >> i) & 1
        ok = True
        for (r, w) in ENTRIES:
            if w + 1 <= Q - r + 1 and b[(r, w)] > b[(r, w + 1)]:
                ok = False
                break
            if r == 2:
                # boundary lambda_{1,w} = 1 iff w >= wstar (mu_5=mu_6=1 when p_6=0)
                prev = 1 if w >= wstar else 0
            else:
                prev = b[(r - 1, w)]
            if b[(r, w)] > prev:
                ok = False
                break
        if ok:
            res.append(b)
    return res


def main():
    feas = {ws: feasible_arrays(ws) for ws in range(1, 6)}
    for ws in feas:
        print(f"w*={ws}: {len(feas[ws])} feasible Boolean arrays")
    M = {}
    for n in range(2, 8):
        Br = {r: comb(n + r - 2, r) for r in range(2, Q + 1)}
        for ws in range(1, 6):
            best = None
            for b in feas[ws]:
                val = 0
                for r in range(2, Q + 1):
                    s = sum(b[(r, w)] for w in range(1, Q - r + 1))
                    val += Br[r] * (n * s - Q * b[(r, Q - r + 1)])
                if best is None or val < best:
                    best = val
            M[(n, ws)] = best
    for n in range(2, 8):
        print(f"n={n}: M_w = {[M[(n,ws)] for ws in range(1,6)]}")
    for n in range(3, 7):
        const = 6 * n * (n - 1) - n * n + comb(n + 5, 6)

        def comps(total, parts):
            if parts == 1:
                yield (total,)
                return
            for x in range(total + 1):
                for rest in comps(total - x, parts - 1):
                    yield (x,) + rest
        cnt = 0
        minS = None
        for nj in comps(n - 1, 5):
            mu = [Fraction(sum(nj[:w]), n - 1) for w in range(1, 6)]
            Lp = sum((j - 1) * nj[j - 1] for j in range(2, 6))
            qmin = Fraction(0)
            prev = Fraction(0)
            for ws in range(1, 6):
                length = mu[ws - 1] - prev
                qmin += length * M[(n, ws)]
                prev = mu[ws - 1]
            S = const - n * Lp + qmin
            cnt += 1
            if minS is None or S < minS[0]:
                minS = (S, nj, Lp, qmin)
        print(f"n={n}: profiles={cnt} min relaxation slack={minS[0]} = {float(minS[0]):.3f} at nj={minS[1]} Lp={minS[2]} Qmin={minS[3]}")


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""q=8 exact-rational model builder (general profiles p_7=0), adapted from
research/general-profiles/q7_small_lp_exact.py and q7_n67_lp_exact.py."""
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement

Q = 10

def ffloor(x): return x.numerator // x.denominator
def fceil(x): return -((-x.numerator) // x.denominator)

def all_profiles(n, q=Q):
    # p_1+...+p_{q-2}=n, p_1>=1
    def rec(level, rem):
        if level == q - 2:
            yield (rem,)
            return
        for v in range(rem + 1):
            for tail in rec(level + 1, rem - v):
                yield (v,) + tail
    for p1 in range(1, n + 1):
        for rest in rec(2, n - p1):
            yield (p1,) + rest

def BPs(q=Q):
    return sorted(set(F(a, b) for b in range(1, q) for a in range(b + 1)))

def cell_list(q=Q):
    bps = BPs(q)
    out = []
    for i in range(len(bps) - 1):
        a, b = bps[i], bps[i+1]
        out.append((a, a, False))          # closed point at a
        out.append((a, b, True))           # open interval (a,b)
    return out

def Kfun(n, q=Q):
    return n * (n - 1) * (q - 1) + comb(n + q - 2, q - 1) - n * n

def build_model(p, lam, mu, is_open, with_C=False, q=Q):
    """Build exact LP relaxation.
    p = (p1,...,p_{q-2}) with p_{q-1}=0.
    Cell: alpha=rho/m in [lam,mu] if not is_open, or (lam,mu) if is_open.
    Variables: x_{tau,j} >=0; if with_C also z_{r,j} in [0,1] (to be fixed/branched).
    Objective: const + sum coeff_i x_i  (a lower bound for G_q(S)).
    Returns dict.
    """
    n = sum(p)
    Lp = sum((j - 1) * p[j - 1] for j in range(1, q - 1))
    b = {1: p[0] - 1}
    for j in range(2, q - 1):
        b[j] = p[j - 1]
    b = {j: v for j, v in b.items() if v > 0}
    supports = sorted(b)
    types = []
    for r in range(2, q + 1):
        for cu in combinations_with_replacement(supports, r):
            cnt = {}
            for u in cu:
                cnt[u] = cnt.get(u, 0) + 1
            cap = 1
            for u, k in cnt.items():
                cap *= comb(b[u] + k - 1, k)
            n1 = cnt.get(1, 0)
            S = sum(cu)
            c1 = n1 - r + 1
            if c1 >= 0:
                tmin = S + ffloor(F(c1) * lam)
            else:
                tmin = S + ffloor(F(c1) * mu)
            tmax = S + fceil(F(r) - F(r - 1) * lam) - 1
            lo = max(r, tmin, 2)
            hi = min(q, tmax)
            if lo <= hi:
                types.append((r, tuple(sorted(cnt.items())), cap, S, lo, hi))

    vars_ = []
    for ti, T in enumerate(types):
        for j in range(T[4], T[5] + 1):
            vars_.append((ti, j))
    N = len(vars_)

    if is_open:
        extra = F(1) if lam == 0 else F(1, lam.denominator)
    else:
        extra = F(0)
    const = F(Kfun(n, q)) - n * Lp + lam * n + extra
    coeff = [F(n * (q - j) - q) + lam for (ti, j) in vars_]

    rows = []
    def add(d, ub):
        dd = {i: F(v) for i, v in d.items() if v != 0}
        if dd:
            rows.append((dd, F(ub)))

    bytype = {}
    for i, (ti, j) in enumerate(vars_):
        bytype.setdefault(ti, []).append(i)
    for ti, T in enumerate(types):
        if ti in bytype:
            add({i: 1 for i in bytype[ti]}, T[2])

    byr = {}
    for i, (ti, j) in enumerate(vars_):
        byr.setdefault(types[ti][0], []).append(i)
    for r in range(2, q + 1):
        if r in byr:
            add({i: 1 for i in byr[r]}, comb(n + r - 2, r))

    def hdict(r, w):
        return {i: 1 for i, (ti, j) in enumerate(vars_)
                if types[ti][0] == r and r <= j <= min(q, r + w - 1)}
    pfull = {j: p[j - 1] for j in range(1, q - 1)}
    def h1(w):
        return sum(pfull.get(j, 0) for j in range(1, min(w, q - 1) + 1)) - 1
    Hcache = {(r, w): hdict(r, w) for w in range(1, q + 1) for r in range(2, q + 1)}
    for w in range(1, q + 1):
        H1 = h1(w)
        for r in range(2, q + 1):
            cur = Hcache[(r, w)]
            if r == 2:
                if cur:
                    add({i: 2 * v for i, v in cur.items()}, (H1 + 1) * H1)
            else:
                prev = Hcache[(r - 1, w)]
                e = {}
                for i, v in cur.items(): e[i] = e.get(i, 0) + r * v
                for i, v in prev.items(): e[i] = e.get(i, 0) - (H1 + r - 1) * v
                add(e, 0)

    bv = {}
    for r in range(2, q + 1):
        for j in range(r, q + 1):
            bv[(r, j)] = [i for i, (ti, jj) in enumerate(vars_)
                          if types[ti][0] == r and jj == j]
    pairs = [(r, j) for r in range(2, q + 1) for j in range(r, q + 1) if bv[(r, j)]]
    P = len(pairs)
    pid = {pr: k for k, pr in enumerate(pairs)}

    if with_C:
        TOT = N + P
        cvec = coeff + [F(0)] * P
        # beta_{r,j} <= B_r z_{r,j}
        for (r, j) in pairs:
            d = {i: 1 for i in bv[(r, j)]}
            d[N + pid[(r, j)]] = -F(comb(n + r - 2, r))
            add(d, 0)
        for k in range(P):
            add({N + k: 1}, 1)
        Mbig = F(sum(comb(n + r - 2, r) for r in range(2, q + 1))
                 + sum(b.values()) + 10)
        strata = []
        for j in sorted(b):
            strata.append((j, 1, None, b[j]))
        for (r, j) in pairs:
            strata.append((j, r, pid[(r, j)], None))
        for ia, (u, r, pia, fixa) in enumerate(strata):
            for ib in range(ia, len(strata)):
                v, s, pib, fixb = strata[ib]
                t = r + s
                Bt = F(comb(n + t - 2, t))
                d = {}
                if t <= q:
                    for l in range(t, min(q, u + v - 2) + 1):
                        for i in bv.get((t, l), []):
                            d[i] = d.get(i, 0) + 1
                if r >= 2:
                    for i in bv.get((r, u), []): d[i] = d.get(i, 0) + 1
                if s >= 2:
                    for i in bv.get((s, v), []): d[i] = d.get(i, 0) + 1
                cb = F(fixa if r == 1 else 0) + F(fixb if s == 1 else 0)
                nz = 0
                if r >= 2:
                    d[N + pia] = d.get(N + pia, 0) + Mbig; nz += 1
                if s >= 2:
                    d[N + pib] = d.get(N + pib, 0) + Mbig; nz += 1
                add(d, Bt + 1 - cb + nz * Mbig)
    else:
        TOT = N
        cvec = coeff
        pairs = []
        bv = {}
        P = 0

    return dict(const=const, c=cvec, rows=rows, N=N, P=P, TOT=TOT,
                vars=vars_, types=types, pairs=pairs, b=b, bv=bv,
                n=n, p=tuple(p), lam=lam, mu=mu, is_open=is_open, Lp=Lp)

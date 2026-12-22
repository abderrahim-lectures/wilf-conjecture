#!/usr/bin/env python3
"""q=10 base relaxation for full profiles (p_1,...,p_9), including p_9>0.

Same type/level/condensed-Macaulay relaxation as q10_base.py, with b_j = p_j
for 2<=j<=9 and b_1=p_1-1 (Lemma 1.1/1.2 of results/general-profiles.md).
"""
from fractions import Fraction as F
from math import comb
import q10_base as B

Q = 10

def ffloor(x): return x.numerator // x.denominator
def fceil(x): return -((-x.numerator) // x.denominator)

def profiles_full(n, q=Q):
    """p_1+...+p_{q-1}=n, p_1>=1 (length q-1)."""
    res = []
    def rec(level, rem, cur):
        if level == q - 1:
            res.append(tuple(cur + [rem]))
            return
        for v in range(rem + 1):
            rec(level + 1, rem - v, cur + [v])
    for p1 in range(1, n + 1):
        rec(2, n - p1, [p1])
    return res

def profile_cache_full(p, q=Q):
    n = sum(p)
    assert len(p) == q - 1
    Lp = sum((j - 1) * p[j - 1] for j in range(1, q))
    b = {1: p[0] - 1}
    for j in range(2, q):
        b[j] = p[j - 1]
    b = {j: v for j, v in b.items() if v > 0}
    supports = sorted(b)
    cand = []
    for r in range(2, q + 1):
        Smax = q + r - 1
        def rec(idx, rem, S, cnt):
            if rem == 0:
                n1 = cnt.get(1, 0); c1 = n1 - r + 1
                cap = 1
                for u, k in cnt.items(): cap *= comb(b[u] + k - 1, k)
                cand.append((r, tuple(sorted(cnt.items())), cap, S, c1))
                return
            if idx >= len(supports): return
            if S + rem * supports[idx] > Smax: return
            u = supports[idx]
            nxt = supports[idx + 1] if idx + 1 < len(supports) else 1
            for k in range(rem + 1):
                S2 = S + u * k
                if k > 0: cnt[u] = cnt.get(u, 0) + k
                if S2 + (rem - k) * nxt <= Smax:
                    rec(idx + 1, rem - k, S2, cnt)
                if k > 0:
                    if cnt[u] == k: del cnt[u]
                    else: cnt[u] -= k
        rec(0, r, 0, {})
    pfull = {j: p[j - 1] for j in range(1, q)}
    h1vals = {w: sum(pfull.get(j, 0) for j in range(1, min(w, q - 1) + 1)) - 1
              for w in range(1, q + 1)}
    return dict(n=n, Lp=Lp, b=b, cand=cand, h1vals=h1vals)

def base_model_full(p, lam, mu, is_open, cache=None, q=Q):
    if cache is None:
        cache = profile_cache_full(p, q)
    n = cache['n']; Lp = cache['Lp']; b = cache['b']
    fl_lam = {c: ffloor(F(c) * lam) for c in range(-q, q + 2)}
    fl_mu = {c: ffloor(F(c) * mu) for c in range(-q, q + 2)}
    tmax_add = {r: fceil(F(r) - F(r - 1) * lam) - 1 for r in range(2, q + 1)}
    types = []
    for (r, cntt, cap, S, c1) in cache['cand']:
        tmin = S + (fl_lam[c1] if c1 >= 0 else fl_mu[c1])
        tmax = S + tmax_add[r]
        lo = max(r, tmin, 2); hi = min(q, tmax)
        if lo <= hi:
            types.append((r, cntt, cap, S, lo, hi))
    vars_ = []
    for ti, T in enumerate(types):
        for j in range(T[4], T[5] + 1):
            vars_.append((ti, j))
    N = len(vars_)
    extra = (F(1) if lam == 0 else F(1, lam.denominator)) if is_open else F(0)
    const = F(B.Kfun(q, n)) - n * Lp + lam * n + extra
    coeff = [F(n * (q - j) - q) + lam for (ti, j) in vars_]
    rows = []
    def add(d, ub):
        dd = {i: v for i, v in d.items() if v != 0}
        if dd: rows.append((dd, ub))
    bytype = {}
    for i, (ti, j) in enumerate(vars_):
        bytype.setdefault(ti, []).append(i)
    for ti, T in enumerate(types):
        if ti in bytype: add({i: 1 for i in bytype[ti]}, T[2])
    byr = {}
    for i, (ti, j) in enumerate(vars_):
        byr.setdefault(types[ti][0], []).append(i)
    for r in range(2, q + 1):
        if r in byr: add({i: 1 for i in byr[r]}, comb(n + r - 2, r))
    pfull = {j: p[j - 1] for j in range(1, q)}
    def h1(w):
        return sum(pfull.get(j, 0) for j in range(1, min(w, q - 1) + 1)) - 1
    Hcache = {(r, w): {} for w in range(1, q + 1) for r in range(2, q + 1)}
    for i, (ti, j) in enumerate(vars_):
        r = types[ti][0]
        for w in range(max(1, j - r + 1), q + 1):
            Hcache[(r, w)][i] = 1
    for w in range(1, q + 1):
        H1 = h1(w)
        for r in range(2, q + 1):
            cur = Hcache[(r, w)]
            if r == 2:
                if cur: add({i: 2 * v for i, v in cur.items()}, (H1 + 1) * H1)
            else:
                prev = Hcache[(r - 1, w)]
                e = {}
                for i, v in cur.items(): e[i] = e.get(i, 0) + r * v
                for i, v in prev.items(): e[i] = e.get(i, 0) - (H1 + r - 1) * v
                add(e, 0)
    return dict(const=const, c=coeff, rows=rows, N=N, vars=vars_, types=types,
                b=b, n=n, p=tuple(p), lam=lam, mu=mu, is_open=is_open, Lp=Lp)

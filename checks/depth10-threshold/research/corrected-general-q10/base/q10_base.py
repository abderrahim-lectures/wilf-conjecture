#!/usr/bin/env python3
"""q=10 base relaxation (types/levels/condensed Macaulay bands).

Exact rational model reconstructed from the definitions (results/general-profiles.md
Lemma 1.1, Lemma 1.2). Floating point is used only as an LP discovery oracle.
"""
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement

Q = 10
BPS = sorted(set(F(a, b) for b in range(1, Q) for a in range(b + 1)))
assert len(BPS) == 29  # Farey F_9

def ffloor(x): return x.numerator // x.denominator
def fceil(x): return -((-x.numerator) // x.denominator)

def profiles(n, q=Q):
    """p_1+...+p_{q-2}=n, p_1>=1 (p_{q-1}=0)."""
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

def cell_list(q=Q):
    """56 cells: 28 closed points + 28 open intervals (last endpoint 1 excluded)."""
    out = []
    for i in range(len(BPS) - 1):
        a, b = BPS[i], BPS[i + 1]
        out.append((a, a, False))
        out.append((a, b, True))
    return out

def Phi(q, n): return n * n - comb(n + q - 2, q - 1)
def Bfun(q, n): return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))
def Kfun(q, n): return n * (n - 1) * (q - 1) + comb(n + q - 2, q - 1) - n * n

def profile_cache(p, q=Q):
    n = sum(p)
    Lp = sum((j - 1) * p[j - 1] for j in range(1, q - 1))
    b = {1: p[0] - 1}
    for j in range(2, q - 1):
        b[j] = p[j - 1]
    b = {j: v for j, v in b.items() if v > 0}
    supports = sorted(b)
    cand = []
    # enumerate multisets of size r with weighted sum S <= q+r-1 (necessary for tmin<=q)
    for r in range(2, q + 1):
        Smax = q + r - 1
        # recursive over supports
        def rec(idx, rem, S, cnt):
            if rem == 0:
                n1 = cnt.get(1, 0)
                c1 = n1 - r + 1
                cap = 1
                for u, k in cnt.items():
                    cap *= comb(b[u] + k - 1, k)
                cand.append((r, tuple(sorted(cnt.items())), cap, S, c1))
                return
            if idx >= len(supports):
                return
            # prune: remaining rem elements each at least supports[idx]
            if S + rem * supports[idx] > Smax:
                return
            u = supports[idx]
            # try k copies of u; k from 0..rem, but S+u*k+(rem-k)*next_level <= Smax
            for k in range(rem + 1):
                S2 = S + u * k
                if k > 0:
                    cnt[u] = cnt.get(u, 0) + k
                if S2 + (rem - k) * (supports[idx + 1] if idx + 1 < len(supports) else 1) <= Smax:
                    rec(idx + 1, rem - k, S2, cnt)
                if k > 0:
                    if cnt[u] == k: del cnt[u]
                    else: cnt[u] -= k
        rec(0, r, 0, {})
    pfull = {j: p[j - 1] for j in range(1, q - 1)}
    h1vals = {}
    for w in range(1, q + 1):
        h1vals[w] = sum(pfull.get(j, 0) for j in range(1, min(w, q - 1) + 1)) - 1
    return dict(n=n, Lp=Lp, b=b, cand=cand, h1vals=h1vals)

def base_model(p, lam, mu, is_open, cache=None, q=Q):
    n = sum(p)
    if cache is None:
        cache = profile_cache(p, q)
    Lp = cache['Lp']; b = cache['b']
    fl_lam = {c: ffloor(F(c) * lam) for c in range(-q, q + 2)}
    fl_mu = {c: ffloor(F(c) * mu) for c in range(-q, q + 2)}
    tmax_add = {r: fceil(F(r) - F(r - 1) * lam) - 1 for r in range(2, q + 1)}
    types = []
    for (r, cntt, cap, S, c1) in cache['cand']:
        tmin = S + (fl_lam[c1] if c1 >= 0 else fl_mu[c1])
        tmax = S + tmax_add[r]
        lo = max(r, tmin, 2)
        hi = min(q, tmax)
        if lo <= hi:
            types.append((r, cntt, cap, S, lo, hi))
    vars_ = []
    for ti, T in enumerate(types):
        for j in range(T[4], T[5] + 1):
            vars_.append((ti, j))
    N = len(vars_)
    extra = (F(1) if lam == 0 else F(1, lam.denominator)) if is_open else F(0)
    const = F(Kfun(q, n)) - n * Lp + lam * n + extra
    coeff = [F(n * (q - j) - q) + lam for (ti, j) in vars_]
    rows = []
    def add(d, ub):
        dd = {i: v for i, v in d.items() if v != 0}
        if dd: rows.append((dd, ub))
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
    pfull = {j: p[j - 1] for j in range(1, q - 1)}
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

def verify_dual(model, y_sparse, target=F(-1)):
    N = model['N']; M = len(model['rows'])
    acc = {}; dobj = F(0); seen = set()
    for item in y_sparse:
        ri, num, den = item
        if ri in seen: raise AssertionError(('duplicate row', ri))
        seen.add(ri)
        yi = F(num, den) if isinstance(num, int) else F(num)
        if yi > 0: raise AssertionError(('positive dual', ri, yi))
        d, ub = model['rows'][ri]
        dobj += yi * F(ub)
        for k, a in d.items():
            acc[k] = acc.get(k, F(0)) + yi * F(a)
    for k in range(N):
        if acc.get(k, F(0)) > model['c'][k]:
            raise AssertionError(('dual infeasible', k, acc.get(k, F(0)), model['c'][k]))
    lb = model['const'] + dobj
    if lb <= target:
        raise AssertionError(('bound <= target', lb, target))
    return lb

def model_bounds(model):
    return [(0, None)] * model['N']


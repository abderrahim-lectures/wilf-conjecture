#!/usr/bin/env python3
"""Independent exact model builder for the q=11,12 cell-free/cell-wise
base relaxation of results/corrected-q1112.md.

Written from the definitions in results/corrected-q1112.md sections 2--3.
All coefficients/bounds are Python integers (Fractions only for cells).
No import from research/corrected-q1112/.
"""
from fractions import Fraction as F
from math import comb


def Kfun(q, n):
    return n * (n - 1) * (q - 1) + comb(n + q - 2, q - 1) - n * n


def Phi(q, n):
    return n * n - comb(n + q - 2, q - 1)


def Bfun(q, n):
    return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))


def ffloor(x):
    return x.numerator // x.denominator


def fceil(x):
    return -((-x.numerator) // x.denominator)


def profiles(n, q):
    """p_1+...+p_{q-2}=n, p_1>=1, p_{q-1}=0.  Yields tuple length q-2."""
    assert q >= 4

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


def bps(q):
    return sorted(set(F(a, b) for b in range(1, q) for a in range(b + 1)))


def cell_list(q):
    B = bps(q)
    out = []
    for i in range(len(B) - 1):
        a, b = B[i], B[i + 1]
        out.append((a, a, False))
        out.append((a, b, True))
    return out


def profile_data(p, q):
    """Return (n, Lp, b, cand).  cand entries:
    (r, cnt_tuple, cap, S, c1), all types with S<=q+r-1 potentially."""
    p = tuple(p)
    assert len(p) == q - 2 and p[0] >= 1
    n = sum(p)
    Lp = sum((j - 1) * p[j - 1] for j in range(1, q - 1))
    b = {1: p[0] - 1}
    for j in range(2, q - 1):
        b[j] = p[j - 1]
    b = {j: v for j, v in b.items() if v > 0}
    supports = sorted(b)
    cand = []
    for r in range(2, q + 1):
        Smax = q + r - 1

        def rec(idx, rem, S, cnt):
            if rem == 0:
                n1 = cnt.get(1, 0)
                c1 = n1 + 1 - r
                cap = 1
                for u, k in cnt.items():
                    cap *= comb(b[u] + k - 1, k)
                cand.append((r, tuple(sorted(cnt.items())), cap, S, c1))
                return
            if idx >= len(supports):
                return
            if S + rem * supports[idx] > Smax:
                return
            u = supports[idx]
            nxt = supports[idx + 1] if idx + 1 < len(supports) else 1
            for k in range(rem + 1):
                if k > 0:
                    cnt[u] = cnt.get(u, 0) + k
                S2 = S + u * k
                if S2 + (rem - k) * nxt <= Smax:
                    rec(idx + 1, rem - k, S2, cnt)
                if k > 0:
                    if cnt[u] == k:
                        del cnt[u]
                    else:
                        cnt[u] -= k

        rec(0, r, 0, {})
    return n, Lp, b, cand


def base_rows(q, n, p, types, vars_ext):
    """Rows shared by free and cell models.

    vars_ext: list of (type_index, j) for each variable.
    Returns (rows, labels); rows entries (dict{var:coef}, ub int/Fraction).
    """
    rows = []
    labels = []

    def add(d, ub, lab):
        dd = {i: v for i, v in d.items() if v != 0}
        if dd:
            rows.append((dd, ub))
            labels.append(lab)

    bytype = {}
    for i, (ti, j) in enumerate(vars_ext):
        bytype.setdefault(ti, []).append(i)
    for ti, T in enumerate(types):
        if ti in bytype:
            add({i: 1 for i in bytype[ti]}, T[2], ('typecap', ti, T[0], T[1], T[2]))
    byr = {}
    for i, (ti, j) in enumerate(vars_ext):
        byr.setdefault(types[ti][0], []).append(i)
    for r in range(2, q + 1):
        if r in byr:
            add({i: 1 for i in byr[r]}, comb(n + r - 2, r), ('degree', r))
    pfull = {j: p[j - 1] for j in range(1, q - 1)}

    def h1(w):
        return sum(pfull.get(j, 0) for j in range(1, min(w, q - 1) + 1)) - 1

    # Hcache[(r,w)][var]=1 iff r<=j<=min(q,r+w-1)
    Hcache = {(r, w): {} for w in range(1, q + 1) for r in range(2, q + 1)}
    for i, (ti, j) in enumerate(vars_ext):
        r = types[ti][0]
        for w in range(max(1, j - r + 1), q + 1):
            Hcache[(r, w)][i] = 1
    for w in range(1, q + 1):
        H1 = h1(w)
        for r in range(2, q + 1):
            cur = Hcache[(r, w)]
            if r == 2:
                if cur:
                    add({i: 2 * v for i, v in cur.items()},
                        (H1 + 1) * H1, ('band2', w))
            else:
                prev = Hcache[(r - 1, w)]
                e = {}
                for i, v in cur.items():
                    e[i] = e.get(i, 0) + r * v
                for i, v in prev.items():
                    e[i] = e.get(i, 0) - (H1 + r - 1) * v
                add(e, 0, ('band', w, r))
    return rows, labels


def build_free(p, q):
    n, Lp, b, cand = profile_data(p, q)
    types = []
    for (r, cntt, cap, S, c1) in cand:
        lo = max(r, S + min(0, c1), 2)
        hi = min(q, S + r - 1)
        if lo <= hi:
            types.append((r, cntt, cap, S, c1, lo, hi))
    vars_ext = []
    for ti, T in enumerate(types):
        for j in range(T[5], T[6] + 1):
            vars_ext.append((ti, j))
    rows, labels = base_rows(q, n, p, types, vars_ext)
    const = Kfun(q, n) - n * Lp
    coeff = [n * (q - j) - q for (ti, j) in vars_ext]
    return dict(const=const, c=coeff, rows=rows, labels=labels,
                N=len(vars_ext), n=n, p=tuple(p), Lp=Lp, q=q,
                types=types, vars=vars_ext)


def build_cell(p, lam, mu, is_open, q):
    n, Lp, b, cand = profile_data(p, q)
    lam = F(lam); mu = F(mu)
    fl_lam = {c: ffloor(F(c) * lam) for c in range(-2 * q, 2 * q + 2)}
    fl_mu = {c: ffloor(F(c) * mu) for c in range(-2 * q, 2 * q + 2)}
    tmax_add = {r: fceil(F(r) - F(r - 1) * lam) - 1 for r in range(2, q + 1)}
    types = []
    for (r, cntt, cap, S, c1) in cand:
        tmin = S + (fl_lam[c1] if c1 >= 0 else fl_mu[c1])
        tmax = S + tmax_add[r]
        lo = max(r, tmin, 2)
        hi = min(q, tmax)
        if lo <= hi:
            types.append((r, cntt, cap, S, c1, lo, hi))
    vars_ext = []
    for ti, T in enumerate(types):
        for j in range(T[5], T[6] + 1):
            vars_ext.append((ti, j))
    rows, labels = base_rows(q, n, p, types, vars_ext)
    rows = [({k: F(v) for k, v in d.items()}, F(ub)) for d, ub in rows]
    extra = (F(1) if lam == 0 else F(1, lam.denominator)) if is_open else F(0)
    const = F(Kfun(q, n)) - n * Lp + lam * n + extra
    coeff = [F(n * (q - j) - q) + lam for (ti, j) in vars_ext]
    return dict(const=const, c=coeff, rows=rows, labels=labels,
                N=len(vars_ext), n=n, p=tuple(p), Lp=Lp, q=q,
                lam=lam, mu=mu, op=bool(is_open),
                types=types, vars=vars_ext)

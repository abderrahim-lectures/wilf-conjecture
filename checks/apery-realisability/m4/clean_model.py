#!/usr/bin/env python3
"""Clean-room re-derivation (member m4, direction d5) of the support-window
cell-free and cell-wise LP models of results/corrected-q1112.md Sec. 3.

No import of any prior verifier/model code.  All arithmetic is exact
Python int / fractions.Fraction.  Row order follows the public format
specification in corrected-q1112.md Sec. 3.3, so stored certificates can
be indexed.

Rows are stored as (idx_list, coef_list, ub) with integer idx/coef/ub;
the free model objective coefficients are integers, the cell model
objective coefficients are Fractions (n(q-j)-q+lambda).
"""
from math import comb, gcd
from fractions import Fraction as F


def ffloor(x):
    x = F(x)
    return x.numerator // x.denominator


def fceil(x):
    x = F(x)
    return -((-x.numerator) // x.denominator)


def Bfun(q, n):
    return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))


def Phi(q, n):
    return n * n - comb(n + q - 2, q - 1)


def Slack(q, n):
    return (Phi(q, n) - Bfun(q, n)) - (Phi(q - 1, n) - Bfun(q - 1, n))


def Kfun(q, n):
    return n * (n - 1) * (q - 1) + comb(n + q - 2, q - 1) - n * n


def profile_b(p, q):
    """b_1=p_1-1, b_u=p_u (2<=u<=q-2), zero entries dropped."""
    assert len(p) == q - 2
    assert p[0] >= 1
    b = {}
    if p[0] - 1 > 0:
        b[1] = p[0] - 1
    for u in range(2, q - 1):
        if p[u - 1] > 0:
            b[u] = p[u - 1]
    return b


def profile_Lp(p, q):
    return sum((j - 1) * p[j - 1] for j in range(1, q - 1))


_CAND_CACHE = {}


def candidates(p, q):
    """All multisets tau of r>=2 levels from b with S_tau <= q+r-1.

    Order: r=2..q; inside each r, lexicographic in multiplicities of the
    sorted active levels (0 first), as in the public format spec.
    Returns list of (r, cnt_tuple, cap, S, c1).
    """
    key = (tuple(p), q)
    if key in _CAND_CACHE:
        return _CAND_CACHE[key]
    b = profile_b(p, q)
    levels = sorted(b)
    out = []
    for r in range(2, q + 1):
        Smax = q + r - 1

        def rec(idx, rem, S, cnt):
            if rem == 0:
                n1 = cnt.get(1, 0)
                c1 = n1 + 1 - r
                cap = 1
                for u, k in cnt.items():
                    cap *= comb(b[u] + k - 1, k)
                out.append((r, tuple(sorted(cnt.items())), cap, S, c1))
                return
            if idx >= len(levels):
                return
            u = levels[idx]
            nxt = levels[idx + 1] if idx + 1 < len(levels) else 1
            for k in range(rem + 1):
                if k > 0:
                    cnt[u] = cnt.get(u, 0) + k
                S2 = S + u * k
                if S2 + (rem - k) * nxt <= Smax:
                    rec(idx + 1, rem - k, S2, cnt)
                if k > 0:
                    del cnt[u]

        rec(0, r, 0, {})
    _CAND_CACHE[key] = out
    return out


def _make_types(p, q, kind, lam=None, mu=None):
    """Window-filtered types (r,cnt,cap,S,lo,hi) in candidate order."""
    cand = candidates(p, q)
    n = sum(p)
    types = []
    if kind == 'free':
        for (r, cntt, cap, S, c1) in cand:
            lo = max(r, S + min(0, c1), 2)
            hi = min(q, S + r - 1)
            if lo <= hi:
                types.append((r, cntt, cap, S, lo, hi))
    else:
        fl_lam = {c1: ffloor(F(c1) * lam) for c1 in range(-2 * q, 2 * q + 2)}
        fl_mu = {c1: ffloor(F(c1) * mu) for c1 in range(-2 * q, 2 * q + 2)}
        tmax_add = {r: fceil(F(r) - F(r - 1) * lam) - 1 for r in range(2, q + 1)}
        for (r, cntt, cap, S, c1) in cand:
            tmin = S + (fl_lam[c1] if c1 >= 0 else fl_mu[c1])
            tmax = S + tmax_add[r]
            lo = max(r, tmin, 2)
            hi = min(q, tmax)
            if lo <= hi:
                types.append((r, cntt, cap, S, lo, hi))
    return types


def _build_model(p, q, kind, lam=None, mu=None, is_open=False):
    n = sum(p)
    Lp = profile_Lp(p, q)
    types = _make_types(p, q, kind, lam, mu)
    # variable layout: contiguous by type, ascending j
    starts = []
    N = 0
    for (r, cntt, cap, S, lo, hi) in types:
        starts.append(N)
        N += hi - lo + 1
    rows = []

    def add(ids, coefs, ub):
        if ids:
            rows.append((ids, coefs, ub))

    # (3.1) type capacities, type-index order
    for ti, (r, cntt, cap, S, lo, hi) in enumerate(types):
        st = starts[ti]
        add(list(range(st, st + hi - lo + 1)), [1] * (hi - lo + 1), cap)
    # (3.2) degree caps r=2..q
    for r in range(2, q + 1):
        ids = []
        for ti, (tr, cntt, cap, S, lo, hi) in enumerate(types):
            if tr == r:
                st = starts[ti]
                ids.extend(range(st, st + hi - lo + 1))
        add(ids, [1] * len(ids), comb(n + r - 2, r))
    # (2.2) condensed Macaulay bands, w=1..q, r=2..q
    pfull = {j: p[j - 1] for j in range(1, q - 1)}

    def h1(w):
        return sum(pfull.get(j, 0) for j in range(1, min(w, q - 1) + 1)) - 1

    for w in range(1, q + 1):
        H1 = h1(w)
        for r in range(2, q + 1):
            if r == 2:
                ids = []
                for ti, (tr, cntt, cap, S, lo, hi) in enumerate(types):
                    if tr == r:
                        c = min(hi, r + w - 1) - lo + 1
                        if c > 0:
                            st = starts[ti]
                            ids.extend(range(st, st + c))
                add(ids, [2] * len(ids), (H1 + 1) * H1)
            else:
                ids = []
                coefs = []
                for ti, (tr, cntt, cap, S, lo, hi) in enumerate(types):
                    if tr == r:
                        c = min(hi, r + w - 1) - lo + 1
                        if c > 0:
                            st = starts[ti]
                            ids.extend(range(st, st + c))
                            coefs.extend([r] * c)
                for ti, (tr, cntt, cap, S, lo, hi) in enumerate(types):
                    if tr == r - 1:
                        c = min(hi, (r - 1) + w - 1) - lo + 1
                        if c > 0:
                            st = starts[ti]
                            ids.extend(range(st, st + c))
                            coefs.extend([-(H1 + r - 1)] * c)
                add(ids, coefs, 0)
    vars_ = []
    for ti, (r, cntt, cap, S, lo, hi) in enumerate(types):
        for j in range(lo, hi + 1):
            vars_.append((ti, j))
    if kind == 'free':
        const = Kfun(q, n) - n * Lp
        coefs_obj = [n * (q - j) - q for (ti, j) in vars_]
        return dict(kind='free', q=q, n=n, p=tuple(p), const=const, c=coefs_obj,
                    c_den=1, c_num=coefs_obj, rows=rows, N=N, Lp=Lp)
    else:
        extra = (F(1) if lam == 0 else F(1, lam.denominator)) if is_open else F(0)
        const = F(Kfun(q, n)) - n * Lp + lam * n + extra
        c = [F(n * (q - j) - q) + lam for (ti, j) in vars_]
        c_den = lam.denominator
        c_num = [(n * (q - j) - q) * c_den + lam.numerator for (ti, j) in vars_]
        return dict(kind='cell', q=q, n=n, p=tuple(p), lam=lam, mu=mu, op=bool(is_open),
                    const=const, c=c, c_den=c_den, c_num=c_num, rows=rows, N=N, Lp=Lp)


def build_free(p, q):
    return _build_model(p, q, 'free')


def build_cell(p, lam, mu, is_open, q):
    return _build_model(p, q, 'cell', F(lam), F(mu), bool(is_open))


def farey_points(N):
    pts = {F(0), F(1)}
    for b in range(1, N + 1):
        for a in range(b + 1):
            pts.add(F(a, b))
    return sorted(pts)


def cells(q):
    """Farey cells of order q-1 in [0,1): closed point then open interval."""
    pts = farey_points(q - 1)
    out = []
    for i in range(len(pts) - 1):
        a, b = pts[i], pts[i + 1]
        out.append((a, a, False))
        out.append((a, b, True))
    return out

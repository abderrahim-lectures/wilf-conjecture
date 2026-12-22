#!/usr/bin/env python3
"""Independent from-scratch exact model builder for the q=10 base relaxation.

No imports from q10_base.py.  All formulas are encoded directly from
results/general-profiles.md Lemma 1.1 (identity) and Lemma 1.2 (Macaulay bands)
and the definition of the q=10 Farey cells.  All model rationals are stored
with one common denominator per cell so exact dual verification is integer-only.
"""
from fractions import Fraction as F
from math import comb

Q = 10
BPS = sorted(set(F(a, b) for b in range(1, 10) for a in range(b + 1)))

def fl(x): return x.numerator // x.denominator
def ce(x): return -((-x.numerator) // x.denominator)

def _raw_cells():
    out = []
    for i in range(len(BPS) - 1):
        out.append((BPS[i], BPS[i], False))
        out.append((BPS[i], BPS[i + 1], True))
    return out

RAW_CELLS = _raw_cells()

class CellInfo:
    __slots__ = ('lam','mu','op','b','a','fl_lam','fl_mu','tmax_add','extra_b')
    def __init__(self, lam, mu, op):
        self.lam = lam; self.mu = mu; self.op = op
        self.b = lam.denominator; self.a = lam.numerator
        self.fl_lam = {c: fl(F(c) * lam) for c in range(-10, 12)}
        self.fl_mu = {c: fl(F(c) * mu) for c in range(-10, 12)}
        self.tmax_add = {r: ce(F(r) - F(r - 1) * lam) - 1 for r in range(2, 11)}
        if op:
            self.extra_b = self.b if self.a == 0 else 1
        else:
            self.extra_b = 0

CELLINFO = [CellInfo(*c) for c in RAW_CELLS]

def cells():
    return list(RAW_CELLS)

def profiles(n):
    out = []
    def rec(level, rem, cur):
        if level == 8:
            out.append(tuple(cur + [rem])); return
        for v in range(rem + 1):
            rec(level + 1, rem - v, cur + [v])
    for p1 in range(1, n + 1):
        rec(2, n - p1, [p1])
    return out

_PCACHE = {}

def profile_data(p):
    key = tuple(p)
    d = _PCACHE.get(key)
    if d is not None:
        return d
    n = sum(p)
    Lp = sum((j - 1) * p[j - 1] for j in range(1, 9))
    b = {1: p[0] - 1}
    for j in range(2, 9):
        b[j] = p[j - 1]
    b = {j: v for j, v in b.items() if v > 0}
    supp = sorted(b)
    cand = []
    for r in range(2, 11):
        Smax = 10 + r - 1
        def rec(idx, rem, S, cnt):
            if rem == 0:
                n1 = cnt.get(1, 0)
                c1 = n1 - r + 1
                cap = 1
                for u, k in cnt.items():
                    cap *= comb(b[u] + k - 1, k)
                cand.append((r, tuple(sorted(cnt.items())), cap, S, c1))
                return
            if idx >= len(supp):
                return
            if S + rem * supp[idx] > Smax:
                return
            u = supp[idx]
            nxt = supp[idx + 1] if idx + 1 < len(supp) else 1
            for k in range(rem + 1):
                S2 = S + u * k
                if k > 0:
                    cnt[u] = cnt.get(u, 0) + k
                if S2 + (rem - k) * nxt <= Smax:
                    rec(idx + 1, rem - k, S2, cnt)
                if k > 0:
                    if cnt[u] == k:
                        del cnt[u]
                    else:
                        cnt[u] -= k
        rec(0, r, 0, {})
    h1 = {}
    for w in range(1, 11):
        h1[w] = sum(p[j - 1] for j in range(1, min(w, 8) + 1)) - 1
    K = n * (n - 1) * 9 + comb(n + 8, 9) - n * n
    d = dict(n=n, Lp=Lp, b=b, cand=cand, h1=h1, K=K)
    _PCACHE[key] = d
    return d

def build_model(p, ci):
    """ci is a CellInfo (or raw tuple for convenience)."""
    if not isinstance(ci, CellInfo):
        ci = CellInfo(*ci)
    pd = profile_data(p)
    n = pd['n']; cand = pd['cand']; b = pd['b']
    fl_lam = ci.fl_lam; fl_mu = ci.fl_mu; tmax_add = ci.tmax_add
    types = []
    for (r, cntt, cap, S, c1) in cand:
        tmin = S + (fl_lam[c1] if c1 >= 0 else fl_mu[c1])
        tmax = S + tmax_add[r]
        lo = r if r >= tmin else tmin
        if lo < 2: lo = 2
        hi = 10 if 10 <= tmax else tmax
        if lo <= hi:
            types.append((r, cntt, cap, S, lo, hi))
    vars_ = []
    for ti, T in enumerate(types):
        for j in range(T[4], T[5] + 1):
            vars_.append((ti, j))
    N = len(vars_)
    bd = ci.b; a = ci.a
    nLp = n * pd['Lp']
    const_num = (pd['K'] - nLp) * bd + n * a + ci.extra_b
    cnum = [(n * (10 - j) - 10) * bd + a for (ti, j) in vars_]
    rows = []
    def add(d, ub):
        dd = {i: v for i, v in d.items() if v != 0}
        if dd:
            rows.append((dd, ub))
    bytype = {}
    for i, (ti, j) in enumerate(vars_):
        bytype.setdefault(ti, []).append(i)
    for ti, T in enumerate(types):
        if ti in bytype:
            add({i: 1 for i in bytype[ti]}, T[2])
    byr = {}
    for i, (ti, j) in enumerate(vars_):
        byr.setdefault(types[ti][0], []).append(i)
    for r in range(2, 11):
        if r in byr:
            add({i: 1 for i in byr[r]}, comb(n + r - 2, r))
    h1 = pd['h1']
    H = {}
    for w in range(1, 11):
        for r in range(2, 11):
            H[(r, w)] = {}
    for i, (ti, j) in enumerate(vars_):
        r = types[ti][0]
        for w in range(j - r + 1 if j - r + 1 > 1 else 1, 11):
            H[(r, w)][i] = 1
    for w in range(1, 11):
        H1 = h1[w]
        for r in range(2, 11):
            cur = H[(r, w)]
            if r == 2:
                if cur:
                    add({i: 2 * v for i, v in cur.items()}, (H1 + 1) * H1)
            else:
                prev = H[(r - 1, w)]
                e = {}
                for i, v in cur.items():
                    e[i] = e.get(i, 0) + r * v
                for i, v in prev.items():
                    e[i] = e.get(i, 0) - (H1 + r - 1) * v
                add(e, 0)
    return dict(const_num=const_num, const_den=bd, cnum=cnum, cden=bd,
                rows=rows, N=N)

def Phi(n): return n * n - comb(n + 8, 9)
def Bfun(n):
    return min((10 - k) * (n * n - comb(n + k - 1, k)) for k in range(1, 11))

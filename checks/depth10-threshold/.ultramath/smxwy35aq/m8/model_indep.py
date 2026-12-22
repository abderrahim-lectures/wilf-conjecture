#!/usr/bin/env python3
"""Independent exact reconstruction of the q=11/12 base relaxation model.

Written from the definitions in results/depth9-all-profiles.md section 2.1
(with q in place of 9) and results/general-profiles.md Lemma 1.1/1.2.
Only Python integers and fractions.Fraction are used.
"""
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement
from functools import lru_cache
from math import gcd


def fl(x):
    """Floor of a rational Fraction."""
    return x.numerator // x.denominator


def cl(x):
    """Ceiling of a rational Fraction."""
    return -((-x.numerator) // x.denominator)


def Phi(q, n):
    return n * n - comb(n + q - 2, q - 1)


def Bfun(q, n):
    return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))


def Kfun(q, n):
    return n * (n - 1) * (q - 1) + comb(n + q - 2, q - 1) - n * n


def breakpoints(q):
    return sorted({F(a, b) for b in range(1, q) for a in range(b + 1)})


def cells(q):
    bps = breakpoints(q)
    out = []
    for i in range(len(bps) - 1):
        a, b = bps[i], bps[i + 1]
        out.append((a, a, False))
        out.append((a, b, True))
    return out


def profiles_p0(n, q):
    """Profiles (p_1,...,p_{q-1}) with p_{q-1}=0, p_1>=1, sum=n."""
    def rec(level, rem):
        if level == q - 2:
            yield (rem,)
            return
        for v in range(rem + 1):
            for tail in rec(level + 1, rem - v):
                yield (v,) + tail
    for p1 in range(1, n + 1):
        for rest in rec(2, n - p1):
            yield (p1,) + rest + (0,)


@lru_cache(maxsize=512)
def _profile_candidates(p, q):
    """Cell-independent candidate types for profile p at depth q."""
    p = tuple(p)
    b = {1: p[0] - 1}
    for j in range(2, q):
        b[j] = p[j - 1]
    b = {j: v for j, v in b.items() if v > 0}
    supports = sorted(b)
    cand = []
    for r in range(2, q + 1):
        for mult in combinations_with_replacement(supports, r):
            cnt = {}
            for u in mult:
                cnt[u] = cnt.get(u, 0) + 1
            cap = 1
            for u, k in cnt.items():
                cap *= comb(b[u] + k - 1, k)
            n1 = cnt.get(1, 0)
            S = sum(mult)
            c1 = n1 + 1 - r
            cand.append((r, tuple(sorted(cnt.items())), cap, S, c1))
    return tuple(cand), tuple(sorted(b.items()))


def build_model(p, lam, mu, is_open, q):
    """Exact LP relaxation.  Variable and row ordering matches the stored
    certificates (types by r then multiset; variables by type then level j)."""
    p = tuple(p)
    n = sum(p)
    assert len(p) == q - 1 and p[0] >= 1 and p[-1] == 0
    Lp = sum((j - 1) * p[j - 1] for j in range(1, q))
    cand, bitems = _profile_candidates(p, q)
    b = dict(bitems)

    types = []
    for (r, cnt_t, cap, S, c1) in cand:
        if c1 >= 0:
            tmin = S + fl(F(c1) * lam)
        else:
            tmin = S + fl(F(c1) * mu)
        tmax = S + cl(F(r) - F(r - 1) * lam) - 1
        lo = max(r, tmin, 2)
        hi = min(q, tmax)
        if lo <= hi:
            types.append((r, cnt_t, cap, S, lo, hi))

    vars_ = []
    for ti, T in enumerate(types):
        for j in range(T[4], T[5] + 1):
            vars_.append((ti, j))
    N = len(vars_)

    if is_open:
        extra = F(1) if lam == 0 else F(1, lam.denominator)
    else:
        extra = F(0)
    const = F(Kfun(q, n)) - n * Lp + lam * n + extra
    cvec = [F(n * (q - j) - q) + lam for (ti, j) in vars_]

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

    pfull = {j: p[j - 1] for j in range(1, q)}

    def h1(w):
        return sum(pfull.get(j, 0) for j in range(1, min(w, q - 1) + 1)) - 1

    H = {}
    for w in range(1, q + 1):
        for r in range(2, q + 1):
            H[(r, w)] = {i: 1 for i, (ti, j) in enumerate(vars_)
                         if types[ti][0] == r and r <= j <= min(q, r + w - 1)}
    for w in range(1, q + 1):
        H1 = h1(w)
        for r in range(2, q + 1):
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

    return dict(const=const, c=cvec, rows=rows, N=N, n=n, p=p, lam=lam,
                mu=mu, is_open=is_open, Lp=Lp, b=b, types=types, vars=vars_)

def verify_dual(model, y_sparse, target=None):
    """Exact weak-duality verification, integer-scaled for speed.

    All model row coefficients and right-hand sides are integers (checked
    below); dual entries are parsed as Fractions.  We clear denominators
    with a common denominator D and do all accumulation in Python ints.
    """
    N = model['N']
    rows = model['rows']
    M = len(rows)
    ys = []
    seen = set()
    D = 1
    for item in y_sparse:
        ri, num, den = item
        if ri in seen:
            raise AssertionError(('duplicate row', ri))
        seen.add(ri)
        if ri < 0 or ri >= M:
            raise AssertionError(('row out of range', ri, M))
        yi = F(num, den)
        if yi > 0:
            raise AssertionError(('positive dual', ri, yi))
        if yi != 0:
            ys.append((ri, yi))
            D = D // gcd(D, yi.denominator) * yi.denominator
    for ck in model['c']:
        if ck.denominator != 1:
            D = D // gcd(D, ck.denominator) * ck.denominator
    acc = [0] * N
    dobj_num = 0
    for ri, yi in ys:
        scale = yi.numerator * (D // yi.denominator)
        d, ub = rows[ri]
        if ub.denominator != 1:
            raise AssertionError(('non-integer ub', ri, ub))
        dobj_num += scale * ub.numerator
        for k, a in d.items():
            if a.denominator != 1:
                raise AssertionError(('non-integer row coeff', ri, k, a))
            acc[k] += scale * a.numerator
    for k in range(N):
        ck = model['c'][k]
        rhs = ck.numerator * (D // ck.denominator)
        if acc[k] > rhs:
            raise AssertionError(('dual infeasible', k, F(acc[k], D), ck))
    lb = model['const'] + F(dobj_num, D)
    if target is not None and lb <= target:
        raise AssertionError(('bound too small', lb, target))
    return lb

def rat(x):
    x = F(x)
    return f"{x.numerator}/{x.denominator}"


def encode_model_for_lean(model, y_sparse, target):
    """Encode N|rows|ubs|c|free|const|y|target for DualCertificateString."""
    def enc_row(d):
        return ','.join(f"{k}:{rat(v)}" for k, v in sorted(d.items()))
    rows_s = ';'.join(enc_row(d) for d, _ in model['rows'])
    ubs_s = ','.join(rat(ub) for _, ub in model['rows'])
    c_s = ','.join(rat(v) for v in model['c'])
    y_s = ','.join(f"{ri}:{rat(F(num, den))}" for ri, num, den in y_sparse)
    return '|'.join([
        str(model['N']), rows_s, ubs_s, c_s, '',
        rat(model['const']), y_s, rat(target)
    ])

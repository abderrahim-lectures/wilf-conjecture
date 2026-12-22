#!/usr/bin/env python3
"""Analytic core for the sharpened level-window Hilbert/Macaulay LP (direction d6, m3).

Exact integer/Fraction arithmetic only in all certificate and verification code.
The only floating point in the package is inside the certificate *generator*
(HiGHS via SciPy), which proposes rational duals that are re-checked exactly.

Sharpened free-window lemma (proved in REPORT.md):
Let x in X = Ap(S,m) be an Apéry element in level I_j, j <= q-1, written
x = j*m + t with t = x - j*m.  Then t != 0 and t != r* := m-1-rho;
moreover for j = 1 one has t >= 1 (because m is the multiplicity).
Thus:
  * level 1 offsets lie in {1,...,r*-1};
  * level u (2 <= u <= q-1) offsets lie in {-rho,...,-1} U {1,...,r*-1}.
For a type tau with n_u summands at level u (summands are in B=P cap L \ {m}),
r=sum n_u, S=sum u*n_u, n1=n_1, c1=n1+1-r, the offset sum T=sum t_i satisfies
  T_min = n1 - rho*(r-n1) <= T <= r*tmax = T_max,
  tmax = r*-1 if r* >= 2 else -1   (and if n1>0 and r*<2 the type is empty).
The Apéry level is j = S + floor((T+rho)/m), hence the sharpened window is
  L_sharp(tau) = max(r, S + floor((T_min+rho)/m), 2)
  H_sharp(tau) = min(q, S + floor((T_max+rho)/m)).
It is contained in the coarse window of Theorem 2.2 of
.ultramath/smxx4qzq2/m6/REPORT.md:
  max(r, S + min(0,c1), 2) <= j <= min(q, S+r-1).
"""
from math import comb
from fractions import Fraction as F


def multiset_count(b, k):
    if k == 0:
        return 1
    if b <= 0:
        return 0
    return comb(b + k - 1, k)


def type_window(q, counts, m, rho, sharpen=True):
    """Return (lo, hi) for a type counts=((u,n_u),...), or None if empty."""
    r = sum(n for _, n in counts)
    if r < 2:
        return None
    S = sum(u * n for u, n in counts)
    n1 = sum(n for u, n in counts if u == 1)
    c1 = n1 + 1 - r
    if not sharpen:
        lo = max(r, S + min(0, c1), 2)
        hi = min(q, S + r - 1)
        return (lo, hi) if lo <= hi else None
    rstar = m - 1 - rho
    if n1 > 0 and rstar < 2:
        return None
    Tmin = n1 - rho * (r - n1)
    tmax = (rstar - 1) if rstar >= 2 else -1
    Tmax = r * tmax
    lo = max(r, S + (Tmin + rho) // m, 2)
    hi = min(q, S + (Tmax + rho) // m)
    return (lo, hi) if lo <= hi else None


def width_bound(q, counts, m, rho, j):
    """Number of integer offset sums T in the level-j interval and [Tmin,Tmax].

    For type counts=((u,n_u),...), x=S*m+T and x in I_j iff
    (j-S)*m-rho <= T <= (j-S+1)*m-rho-1.
    Every Apéry element of type tau and level j has a distinct integer T in
    this intersection, so x_{tau,j} <= width_bound (also <= cap_tau).
    """
    r = sum(k for _, k in counts)
    if r < 2:
        return 0
    S = sum(u * k for u, k in counts)
    n1 = sum(k for u, k in counts if u == 1)
    rstar = m - 1 - rho
    if n1 > 0 and rstar < 2:
        return 0
    Tmin = n1 - rho * (r - n1)
    tmax = (rstar - 1) if rstar >= 2 else -1
    Tmax = r * tmax
    loT = max(Tmin, (j - S) * m - rho)
    hiT = min(Tmax, (j - S + 1) * m - rho - 1)
    return max(0, hiT - loT + 1)


def enumerate_types(q, b, m, rho, sharpen=True):
    """Return list of (counts, r, S, lo, hi, cap) sorted by counts.

    b maps level u (1..q-1) to the number b_u of elements of B at that level:
    b_1 = alpha_1, b_u = p_u for 2<=u<=q-1.
    """
    levels = sorted(u for u, v in b.items() if v > 0)
    out = []

    def rec(i, r, S, n1, cap, counts):
        if i == len(levels):
            if r >= 2 and r <= q:
                win = type_window(q, tuple(counts), m, rho, sharpen)
                if win is not None and cap > 0:
                    lo, hi = win
                    if lo <= hi:
                        ct = tuple((u, k) for u, k in counts if k > 0)
                        out.append((ct, r, S, lo, hi, cap))
            return
        u = levels[i]
        bv = b[u]
        for k in range(0, q + 1):
            nS = S + u * k
            if k > 0 and nS > 2 * q:
                break
            w = multiset_count(bv, k)
            counts.append((u, k))
            rec(i + 1, r + k, nS, n1 + (k if u == 1 else 0), cap * w, counts)
            counts.pop()

    rec(0, 0, 0, 0, 1, [])
    out.sort(key=lambda t: t[0])
    return out


def parse_row(t, q):
    """Parse a signature row:
    L, alpha_1..alpha_{q-1}, p_2..p_{q-1}, n, D, delta, alpha_q, p_q, m, e, rho, 0, 0.
    Returns dict.
    """
    L = t[0]
    a = tuple(t[1:q])
    ps = tuple(t[q:2 * q - 2])
    idx = 2 * q - 2
    n, D, delta, aq, pq, m, e, rho = t[idx:idx + 8]
    p = (a[0] + 1,) + ps
    b = {1: a[0]}
    for u in range(2, q):
        b[u] = p[u - 1]
    return dict(L=L, alpha=a, p=p, b=b, aq=aq, pq=pq, m=m, e=e, rho=rho,
                n=n, D=D, delta=delta)


def key_from_row(t, q):
    a = tuple(t[1:q])
    ps = tuple(t[q:2 * q - 2])
    idx = 2 * q - 2
    aq = t[idx + 3]
    p = (a[0] + 1,) + ps
    return (a, p, aq)


def build_model(q, alpha, p, aq, m, rho, sharpen=True, use_width=False):
    """Build the row-level level-profile Hilbert/Macaulay LP.

    Variables x_{tau,j} are ordered by (type_index, j).  Rows:
      equality: level j=2..q
      ('C', counts): type capacity
      ('W', counts, j): per-level offset-interval bound x_{tau,j} <= width
                        (included only when width < cap_tau; adds a valid
                        analytic upper bound from the sharpened offset lemma)
      ('D', r): degree cap
      ('M2', w): r=2 condensed Macaulay row
      ('M', r, w): r>=3 condensed Macaulay row (normalized as in build_model
                   of gen_farkas.py: r*cur - (h1+r-1)*prev <= 0)
    """
    n = sum(p)
    b = {1: alpha[0]}
    for u in range(2, q):
        b[u] = p[u - 1]
    tys = enumerate_types(q, b, m, rho, sharpen)
    vars_ = []
    for ti, (counts, r, S, lo, hi, cap) in enumerate(tys):
        for j in range(lo, hi + 1):
            vars_.append((ti, j))
    N = len(vars_)
    var_index = {v: i for i, v in enumerate(vars_)}
    beq = [alpha[j - 1] - p[j - 1] for j in range(2, q)] + [aq]
    eq_data = []
    for j in range(2, q + 1):
        d = {}
        for vi, (ti, jj) in enumerate(vars_):
            if jj == j:
                d[vi] = 1
        eq_data.append(d)
    row_labels = []
    row_ub = []
    rows_data = []
    # C rows
    for ti, (counts, r, S, lo, hi, cap) in enumerate(tys):
        d = {}
        for j in range(lo, hi + 1):
            d[var_index[(ti, j)]] = 1
        row_labels.append(('C', counts))
        row_ub.append(cap)
        rows_data.append(d)
    # W rows: per-level offset-interval upper bounds (only when tighter than cap)
    if use_width:
        for ti, (counts, r, S, lo, hi, cap) in enumerate(tys):
            for j in range(lo, hi + 1):
                w = width_bound(q, counts, m, rho, j)
                if w < cap:
                    row_labels.append(('W', counts, j))
                    row_ub.append(w)
                    rows_data.append({var_index[(ti, j)]: 1})
    # D rows
    for r in range(2, q + 1):
        d = {}
        for vi, (ti, j) in enumerate(vars_):
            if tys[ti][1] == r:
                d[vi] = 1
        if d:
            row_labels.append(('D', r))
            row_ub.append(comb(n + r - 2, r))
            rows_data.append(d)
    # M2 / M rows
    pfull = [0] + list(p)
    for w in range(1, q + 1):
        H1 = sum(pfull[j] for j in range(1, min(w, q - 1) + 1)) - 1
        for r in range(2, q + 1):
            cur = {}
            prev = {}
            for vi, (ti, j) in enumerate(vars_):
                rr = tys[ti][1]
                if rr == r and j <= r + w - 1:
                    cur[vi] = cur.get(vi, 0) + 1
                if rr == r - 1 and j <= r - 1 + w - 1:
                    prev[vi] = prev.get(vi, 0) + 1
            if r == 2:
                if cur:
                    d = {vi: 2 * v for vi, v in cur.items()}
                    row_labels.append(('M2', w))
                    row_ub.append((H1 + 1) * H1)
                    rows_data.append(d)
            else:
                d = {}
                for vi, v in cur.items():
                    d[vi] = d.get(vi, 0) + r * v
                for vi, v in prev.items():
                    d[vi] = d.get(vi, 0) - (H1 + r - 1) * v
                d = {vi: v for vi, v in d.items() if v != 0}
                if d:
                    row_labels.append(('M', r, w))
                    row_ub.append(0)
                    rows_data.append(d)
    return dict(q=q, alpha=tuple(alpha), p=tuple(p), aq=aq, m=m, rho=rho,
                n=n, b=b, tys=tys, vars_=vars_, N=N,
                beq=beq, meq=len(beq), eq_data=eq_data,
                row_labels=row_labels, row_ub=row_ub, rows_data=rows_data)


def exact_check_cert(model, y, z):
    """Exact Fraction check of a Farkas certificate for a row-level model.

    y: list of Fraction (or int) length meq for equalities j=2..q.
    z: dict row_index -> Fraction >=0.
    Conditions:
      coefficient y_j + sum_r z_r coef_{r,x} >= 0 for every variable x;
      rhs = sum_j y_j beq_j + sum_r z_r ub_r < 0.
    Returns (ok, rhs).
    """
    N = model['N']
    coeff = [F(0)] * N
    for j in range(model['meq']):
        yj = F(y[j])
        if yj:
            for vi, coef in model['eq_data'][j].items():
                coeff[vi] += yj * coef
    for ri, zr in z.items():
        zr = F(zr)
        if zr < 0:
            return False, 'negative z'
        for vi, coef in model['rows_data'][ri].items():
            coeff[vi] += zr * coef
    for c in coeff:
        if c < 0:
            return False, 'negative coeff'
    rhs = sum(F(y[j]) * model['beq'][j] for j in range(model['meq']))
    for ri, zr in z.items():
        rhs += F(zr) * model['row_ub'][ri]
    if not (rhs < 0):
        return False, 'rhs not negative'
    return True, rhs

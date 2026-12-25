#!/usr/bin/env python3
"""Independent coarse level-profile Hilbert/Macaulay LP model and exact dual
certificate checker for the symbolic inequalities I3, I4, I5.

This is a compact self-contained implementation of the accepted coarse model
(results/topheavy-beyond-3 / .ultramath/smxx4qzq2/m6): variables x_{tau,j} for
types tau (multisets of primitive levels, size r>=2) in the coarse window
[max(r,S+min(0,c1),2), min(q,S+r-1)], with
  equality rows E_j: sum_{tau: j in window} x_{tau,j} = alpha_j - p_j (j<q),
                     E_q: ... = alpha_q,
  capacity 'C' for each type, degree rows 'D', and condensed Macaulay rows
  'M2' and 'M'.
Only exact Python ints/Fractions are used.
"""
from fractions import Fraction as F
from math import comb


def multiset_count(b, k):
    if k == 0:
        return 1
    if b <= 0:
        return 0
    return comb(b + k - 1, k)


def enumerate_types(q, b):
    """Coarse type list: (counts, r, S, lo, hi, cap)."""
    levels = sorted(u for u, v in b.items() if v > 0)
    out = []

    def rec(i, r, S, n1, cap, counts):
        if i == len(levels):
            if 2 <= r <= q and cap > 0:
                c1 = n1 + 1 - r
                lo = max(r, S + min(0, c1), 2)
                hi = min(q, S + r - 1)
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
            rec(i + 1, r + k, nS, n1 + (k if u == 1 else 0), cap * w,
                counts)
            counts.pop()

    rec(0, 0, 0, 0, 1, [])
    out.sort(key=lambda t: t[0])
    return out


def build_coarse_model(q, alpha, p, aq):
    """alpha=(alpha_1..alpha_{q-1}), p=(p_1..p_{q-1}) with p_1=alpha_1+1."""
    n = sum(p)
    b = {1: alpha[0]}
    for u in range(2, q):
        b[u] = p[u - 1]
    tys = enumerate_types(q, b)
    vars_ = []
    for ti, (counts, r, S, lo, hi, cap) in enumerate(tys):
        for j in range(lo, hi + 1):
            vars_.append((ti, j))
    N = len(vars_)
    var_index = {v: i for i, v in enumerate(vars_)}
    beq = [alpha[j - 1] - p[j - 1] for j in range(2, q)] + [aq]
    meq = q - 1
    eq_data = []
    for j in range(2, q + 1):
        d = {}
        for vi, (ti, jj) in enumerate(vars_):
            if jj == j:
                d[vi] = 1
        eq_data.append(d)
    row_labels, row_ub, rows_data = [], [], []
    for ti, (counts, r, S, lo, hi, cap) in enumerate(tys):
        d = {}
        for j in range(lo, hi + 1):
            d[var_index[(ti, j)]] = 1
        row_labels.append(('C', counts))
        row_ub.append(cap)
        rows_data.append(d)
    for r in range(2, q + 1):
        d = {}
        for vi, (ti, j) in enumerate(vars_):
            if tys[ti][1] == r:
                d[vi] = 1
        if d:
            row_labels.append(('D', r))
            row_ub.append(comb(n + r - 2, r))
            rows_data.append(d)
    pfull = [0] + list(p)
    for w in range(1, q + 1):
        H1 = sum(pfull[j] for j in range(1, min(w, q - 1) + 1)) - 1
        for r in range(2, q + 1):
            cur, prev = {}, {}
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
    return dict(q=q, alpha=tuple(alpha), p=tuple(p), aq=aq, n=n, N=N,
                vars_=vars_, beq=beq, meq=meq, eq_data=eq_data,
                row_labels=row_labels, row_ub=row_ub, rows_data=rows_data)


def check_dual(model, y, z):
    """Exact dual coefficient check.  Returns (ok, info)."""
    N = model['N']
    coeff = [F(0)] * N
    for j in range(model['meq']):
        yj = F(y[j])
        if yj:
            for vi, c in model['eq_data'][j].items():
                coeff[vi] += yj * c
    idx = {lab: i for i, lab in enumerate(model['row_labels'])}
    zused = {}
    for lab, val in z:
        val = F(val)
        if val < 0:
            return False, ('negative z', lab)
        if lab in idx:
            ri = idx[lab]
            zused[ri] = zused.get(ri, F(0)) + val
        # if a capacity label is absent the type has zero capacity and no variables
    for ri, zr in zused.items():
        for vi, c in model['rows_data'][ri].items():
            coeff[vi] += zr * c
    bad = [(vi, model['vars_'][vi], coeff[vi]) for vi in range(N)
           if coeff[vi] < 0]
    rhs = sum(F(y[j]) * model['beq'][j] for j in range(model['meq']))
    for ri, zr in zused.items():
        rhs += zr * model['row_ub'][ri]
    return (len(bad) == 0), dict(bad=bad[:5], rhs=rhs)


def dual_I3(q, alpha, p, aq):
    """alpha=(alpha_1..alpha_{q-1}), p=(p_1..p_{q-1}).

    Returns (ok, rhs) where rhs must equal slack_I3 and all coeffs >=0.
    """
    import inequalities as ineq
    model = build_coarse_model(q, alpha, p, aq)
    A = alpha[0]
    p2 = p[1] if len(p) > 1 else 0
    y = [0] * model['meq']
    y[0] = A - 1
    y[1] = -3
    z = [(('C', ((1, 2),)), 3),
         (('C', ((1, 1), (2, 1))), 3),
         (('C', ((2, 2),)), 3),
         (('M', 3, 1), 1)]
    ok, info = check_dual(model, y, z)
    expected = ineq.slack_I3(A, alpha[1], alpha[2], p[1], p[2])
    return ok and info['rhs'] == expected, (ok, info, expected)


def dual_I4(q, alpha, p, aq):
    """Interior q>=5 or top q=4, hypothesis p2=0."""
    import inequalities as ineq
    model = build_coarse_model(q, alpha, p, aq)
    A = alpha[0]
    p3 = p[2]
    y = [0] * model['meq']
    y[1] = A - 1          # level 3
    y[2] = -4             # level 4
    # all eight coarse types whose window contains level 4 except pure (1,4)
    z = [(('C', ((1, 1), (2, 1))), 4),
         (('C', ((1, 1), (2, 2))), 4),
         (('C', ((1, 1), (3, 1))), 4),
         (('C', ((1, 2), (2, 1))), 4),
         (('C', ((1, 3),)), 4),
         (('C', ((2, 1), (3, 1))), 4),
         (('C', ((2, 2),)), 4),
         (('C', ((2, 3),)), 4),
         (('M', 4, 1), 1)]
    ok, info = check_dual(model, y, z)
    if q == 4:
        expected = ineq.slack_I4_top4(A, alpha[2], aq, p[1], p[2])
    else:
        expected = ineq.slack_I4_interior(A, alpha[2], alpha[3], p[1], p[2], p[3])
    return ok and info['rhs'] == expected, (ok, info, expected)


def dual_I5(q, alpha, p, aq):
    """Interior q>=6 or top q=5, hypothesis p2=p3=0."""
    import inequalities as ineq
    model = build_coarse_model(q, alpha, p, aq)
    A = alpha[0]
    p4 = p[3]
    y = [0] * model['meq']
    y[2] = A - 1          # level 4
    y[3] = -5             # level 5
    # all eighteen coarse types whose window contains level 5 except pure (1,5)
    z = [(('C', ((1, 1), (2, 1), (3, 1))), 5),
         (('C', ((1, 1), (2, 2))), 5),
         (('C', ((1, 1), (2, 3))), 5),
         (('C', ((1, 1), (3, 1))), 5),
         (('C', ((1, 1), (4, 1))), 5),
         (('C', ((1, 2), (2, 1))), 5),
         (('C', ((1, 2), (2, 2))), 5),
         (('C', ((1, 2), (3, 1))), 5),
         (('C', ((1, 3),)), 5),
         (('C', ((1, 3), (2, 1))), 5),
         (('C', ((1, 4),)), 5),
         (('C', ((2, 1), (3, 1))), 5),
         (('C', ((2, 1), (4, 1))), 5),
         (('C', ((2, 2),)), 5),
         (('C', ((2, 2), (3, 1))), 5),
         (('C', ((2, 3),)), 5),
         (('C', ((2, 4),)), 5),
         (('C', ((3, 2),)), 5),
         (('M', 5, 1), 1)]
    ok, info = check_dual(model, y, z)
    if q == 5:
        expected = ineq.slack_I5_top5(A, alpha[3], aq, p[1], p[2], p[3])
    else:
        expected = ineq.slack_I5_interior(A, alpha[3], alpha[4], p[1], p[2], p[3], p[4])
    return ok and info['rhs'] == expected, (ok, info, expected)

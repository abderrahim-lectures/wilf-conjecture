#!/usr/bin/env python3
"""LP relaxation over type-resolved beta tables at depth q (float scipy test)."""
from math import comb
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog


def build_types(nj, q):
    """nj: tuple length q-1 of element counts per level (n_1 = p_1-1, n_j = p_j).
    Returns list of (r, m_tuple, U, cap)."""
    L = q - 1
    types = []
    def rec(u, rem, ms):
        if u == L - 1:
            m = tuple(ms + [rem])
            r = sum(m)
            if r >= 2:
                cap = 1
                for uu in range(L):
                    if m[uu] > 0:
                        cap *= comb(nj[uu] + m[uu] - 1, m[uu])
                U = sum((uu + 1) * m[uu] for uu in range(L))
                if cap > 0:
                    types.append((r, m, U, cap))
            return
        for x in range(rem + 1):
            if x > 0 and nj[u] == 0:
                continue
            rec(u + 1, rem - x, ms + [x])
    for r in range(2, q + 1):
        rec(0, r, [])
    return types


def solve_lp(n, nj, q, alpha):
    """alpha: Fraction in [0,1). Returns (Qmin, S_lb, status)."""
    nj = tuple(nj) + (0,) * (q - 1 - len(nj))
    types = build_types(nj, q)
    L = q - 1
    # variables: (type_index, j)
    var = []
    var_of = {}
    for ti, (r, m, U, cap) in enumerate(types):
        low = U - (r - 1) * alpha
        high = U + r - (r - 1) * alpha
        jlo = max(r, int(np.ceil(float(low) - 1e-12)))
        jhi = min(q, int(np.ceil(float(high) - 1e-12)) - 1)
        for j in range(jlo, jhi + 1):
            var_of[(ti, j)] = len(var)
            var.append((ti, j))
    nv = len(var)
    if nv == 0:
        # no sums possible
        Qmin = 0
        Lp = sum((j - 1) * nj[j - 1] for j in range(2, q))
        const = n * (n - 1) * (q - 2) + sum(comb(n + r - 2, r) for r in range(2, q)) - n * Lp
        return Fraction(0), Fraction(const), 0
    # objective
    c = np.zeros(nv)
    for vi, (ti, j) in enumerate(var):
        c[vi] = n * (q - j) - q
    # constraints: sum_j x_{ti,j} <= cap(ti)
    A_ub = []
    b_ub = []
    for ti, (r, m, U, cap) in enumerate(types):
        row = np.zeros(nv)
        any_ = False
        for j in range(1, q + 1):
            vi = var_of.get((ti, j))
            if vi is not None:
                row[vi] = 1.0
                any_ = True
        if any_:
            A_ub.append(row)
            b_ub.append(float(cap))
    # beta_{j,r} expressions: coefficient rows
    # Macaulay: r h_r^(w) - (h1w + r - 1) h_{r-1}^(w) <= 0
    h1 = [0] * (q + 1)
    for w in range(1, q):
        h1[w] = sum(nj[:w])
    for r in range(2, q + 1):
        for w in range(1, q - r + 2):
            row = np.zeros(nv)
            for vi, (ti, j) in enumerate(var):
                rr = types[ti][0]
                if rr == r and r <= j <= min(q, r + w - 1):
                    row[vi] += r
                if rr == r - 1 and (r - 1) <= j <= min(q, (r - 1) + w - 1):
                    row[vi] -= (h1[w] + r - 1)
            b = 0.0
            if r == 2:
                b = (h1[w] + 1) * h1[w]
            if np.any(row != 0) or b != 0.0:
                A_ub.append(row)
                b_ub.append(b)
    res = linprog(c, A_ub=np.array(A_ub) if A_ub else None, b_ub=np.array(b_ub) if b_ub else None,
                  bounds=(0, None), method='highs')
    if not res.success:
        return None, None, res.status
    Qmin = res.fun
    Lp = sum((j - 1) * nj[j - 1] for j in range(2, q))
    const = n * (n - 1) * (q - 2) + sum(comb(n + r - 2, r) for r in range(2, q)) - n * Lp
    return Fraction(Qmin).limit_denominator(10**6), Fraction(const) + Qmin, 0


if __name__ == '__main__':
    q = 7
    # test concentrated n=3 first: nj=(2,0,0,0,0)
    for nj in [(2,0,0,0,0), (0,0,0,2,0), (1,0,0,0,1), (1,1,0,0,0), (0,1,0,1,0)]:
        n = sum(nj) + 1
        for alpha in [Fraction(0), Fraction(1,5), Fraction(1,2), Fraction(4,5), Fraction(19,20)]:
            if n >= 2:
                Q, S, st = solve_lp(n, nj, q, alpha)
                print(f"n={n} nj={nj} alpha={alpha}: Qmin={Q} S_lb={S} ({float(S) if S is not None else None:.2f})", flush=True)

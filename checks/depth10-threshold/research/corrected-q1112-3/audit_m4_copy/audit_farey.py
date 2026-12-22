#!/usr/bin/env python3
"""Clean-room exact audit (m4, d5) of the Farey line minimum H(q,n) of
results/corrected-q1112.md Theorem 9.6 / .ultramath/smxxp7k8a/m4.

Independent implementation of G_beta (9.2) and its breakpoint partition;
exact Fraction/integer arithmetic only.
"""
import os, json, time
from math import comb
from fractions import Fraction as F


def Bfun(q, n):
    return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))


def G_beta(q, n, beta):
    # eq. (9.2): sum over r=2..q with j(r)=1+floor((1+beta) r) <= q
    obj = n * (n - 1) * (q - 2)
    for r in range(2, q + 1):
        x = (F(1) + beta) * r
        j = 1 + x.numerator // x.denominator
        if j <= q:
            obj += (n * (q - j) - q) * comb(n + r - 2, r)
    return obj


def breakpoints(q):
    pts = {F(0), F(1)}
    for r in range(2, q + 1):
        for a in range(0, r + 1):
            pts.add(F(a, r))
    return sorted(pts)


def contains_unit_or_zero(a, b):
    """True iff [a,b] (a<=b) contains 0 or some 1/k (k>=1)."""
    if a == 0:
        return True
    # a>0: 1/b <= k <= 1/a
    kmin = -((-F(1) / b).numerator // (F(1) / b).denominator)  # ceil(1/b)
    q1 = F(1) / a
    kmax = q1.numerator // q1.denominator
    return kmin <= kmax


def audit(QMAX=30, NMAX=12):
    t0 = time.time()
    saved = json.load(open(os.path.join(
        os.path.dirname(os.path.abspath(__file__)), '..', '..', '..',
        '.ultramath', 'smxxp7k8a', 'm4', 'H_ext.json')))
    saved_cells = 0
    nonunit = []
    grid = {}
    for q in range(10, QMAX + 1):
        pts = breakpoints(q)
        mids = [(pts[i] + pts[i + 1]) / 2 for i in range(len(pts) - 1)]
        # evaluate levels at every left breakpoint and midpoint
        betas = []
        for i in range(len(pts) - 1):
            betas.append(pts[i])
            betas.append((pts[i] + pts[i + 1]) / 2)
        # dedupe while preserving order
        seen = set()
        betas_u = []
        for b in betas:
            if b not in seen:
                seen.add(b)
                betas_u.append(b)
        levels = []
        for b in betas_u:
            lev = []
            for r in range(2, q + 1):
                x = (F(1) + b) * r
                lev.append(1 + x.numerator // x.denominator)
            levels.append(lev)
        row = {}
        for n in range(2, min(NMAX, q + 2) + 1):
            vals = []
            for lev in levels:
                obj = n * (n - 1) * (q - 2)
                for idx, r in enumerate(range(2, q + 1)):
                    j = lev[idx]
                    if j <= q:
                        obj += (n * (q - j) - q) * comb(n + r - 2, r)
                vals.append(obj)
            v = min(vals)
            # all optimal subintervals of the breakpoint partition
            opt = []
            for i in range(len(pts) - 1):
                # value on [pts[i],pts[i+1]) equals value at pts[i]
                # find its index in betas_u (never deduped away except 1)
                b = pts[i]
                obj = G_beta(q, n, b)
                if obj == v:
                    opt.append((pts[i], pts[i + 1]))
            assert opt, (q, n, v)
            is_unit = any(contains_unit_or_zero(a, b) for a, b in opt)
            row[n] = (v, opt, is_unit)
            # lower bound check
            if 2 <= n <= q - 1:
                assert v >= Bfun(q, n) + 1 - n * (n - 1), ('band lb', q, n, v)
            else:
                assert v >= Bfun(q, n) - n * (n - 1), ('band lb n>=q', q, n, v)
                if n >= q:
                    assert v == Bfun(q, n) - n * (n - 1), ('n>=q equality', q, n, v)
            if not is_unit:
                nonunit.append((q, n, v, [(str(a), str(b)) for a, b in opt]))
            # compare with saved table
            key = str(n)
            if str(q) in saved and key in saved[str(q)]:
                srec = saved[str(q)][key]
                saved_cells += 1
                assert srec[0] == v, ('saved value mismatch', q, n, srec[0], v)
                # stored interval must be optimal and its unit flag must agree
                a_s, b_s = F(srec[2]), F(srec[3])
                assert G_beta(q, n, a_s) == v, ('saved interval not optimal', q, n, srec)
                assert bool(srec[4]) == any(contains_unit_or_zero(a, b) for a, b in opt), \
                    ('saved unit flag mismatch', q, n, srec, opt)
        grid[q] = row
        print(f'  q={q}: {len(pts)} breakpoints, H values {[row[n][0] for n in sorted(row)]}', flush=True)
    # the 11 non-unit cells claim
    nu = [(q, n, v, opt) for q, n, v, opt in nonunit]
    assert len(nu) == 11, nu
    assert [(q, n) for q, n, _, _ in nu] == [(22, 3), (22, 4), (22, 5)] + \
        [(28, n) for n in range(3, 11)], nu
    for q, n, v, opt in nu:
        if q == 22:
            assert opt == [('2/13', '3/19')], (q, n, opt)
        if q == 28:
            assert opt == [('2/17', '3/25')], (q, n, opt)
    # saved table cell count
    saved_total = sum(len(v) for v in saved.values())
    # Family B checks at the two displayed non-unit cells
    assert G_beta(28, 10, F(101, 850)) == grid[28][10][0] == -136680908
    assert G_beta(22, 3, F(5, 32)) == grid[22][3][0] == -270
    return dict(qmax=QMAX, nmax=NMAX, computed_cells=sum(len(v) for v in grid.values()),
                saved_cells_compared=saved_cells, saved_cells_total=saved_total,
                nonunit_cells=[(q, n, v, opt) for q, n, v, opt in nu],
                elapsed=round(time.time() - t0, 2))


if __name__ == '__main__':
    print('== independent Farey H(q,n) recomputation ==')
    r = audit()
    print(r)
    print('AUDIT FAREY PASSED')

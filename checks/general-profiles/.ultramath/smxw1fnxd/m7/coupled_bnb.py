#!/usr/bin/env python3
"""Coupled-offset relaxation at q=7: exact branch-and-bound over cells of
(v_1,...,v_{n-1}, alpha) in [0,1]^n for each profile of generator levels.

b_i = (u_i - alpha + v_i) m, alpha = rho/m, v_i = s_i/m.
Multiset M with multiplicities e_i (r = sum e_i, 2<=r<=7):
  L_M = sum e_i u_i + sum e_i v_i - (r-1) alpha,
  level(M) = floor(L_M), and x = sum e_i b_i is Apéry only if L_M < 8.
N_j = #{M : floor(L_M) = j}.
S = K_7(n) + rho - n L_p + sum_j c_j B_j, c_j = n(7-j) - 7, 0 <= B_j <= N_j.
Valid lower bound: S >= K_7(n) - n L_p + rho_lb - sum_{j: c_j<0} |c_j| N_j^ub,
rho_lb = max(1, alpha_lo * n) if alpha_lo > 0 else 0.
"""
from fractions import Fraction
from math import comb


def K7(n):
    return n * (n - 1) * 6 + comb(n + 5, 6) - n * n


def multisets(levels, rmax=7, rmin=2):
    n1 = len(levels)
    res = []

    def rec(i, rem, es):
        if i == n1:
            r = sum(es)
            if rmin <= r <= rmax:
                U = sum(levels[k] * es[k] for k in range(n1))
                res.append((tuple(es), r, U))
            return
        for e in range(rem + 1):
            rec(i + 1, rem - e, es + [e])
    for r in range(rmin, rmax + 1):
        rec(0, r, [])
    return res


def solve_profile(levels, n, verbose=False):
    """Returns (proved, worst_lb, boxes) if proved: LB>=0 on [0,1]^n for all v,alpha."""
    m = len(levels)  # n-1 offsets + 1 alpha = n dims
    Lp = sum(u - 1 for u in levels)
    K = K7(n)
    Ms = multisets(levels)
    negjs = [j for j in range(2, 8) if n * (7 - j) - 7 < 0]
    # coefficient arrays
    A = []  # (e tuple, r, U)
    for (e, r, U) in Ms:
        A.append((e, r, U))
    # Represent a box by lists lo, hi of Fractions for (v_1..v_{n-1}, alpha)
    from fractions import Fraction as F
    start_lo = [F(0)] * n
    start_hi = [F(1)] * n

    def Lminmax(box_lo, box_hi, e, r, U):
        # L = U + sum e_i v_i - (r-1) alpha ; increasing in v_i, decreasing in alpha
        lo = U + sum(e[i] * box_lo[i] for i in range(n - 1)) - (r - 1) * box_hi[n - 1]
        hi = U + sum(e[i] * box_hi[i] for i in range(n - 1)) - (r - 1) * box_lo[n - 1]
        return lo, hi

    def box_lb(box_lo, box_hi):
        # upper bounds on N_j for j in negjs
        ub = {j: 0 for j in negjs}
        for (e, r, U) in A:
            lo, hi = Lminmax(box_lo, box_hi, e, r, U)
            for j in negjs:
                if lo < j + 1 and hi >= j:
                    ub[j] += 1
        neg = sum((- (n * (7 - j) - 7)) * ub[j] for j in negjs)
        a_lo = box_lo[n - 1]
        if a_lo > 0:
            rho_lb = max(F(1), a_lo * n)
        else:
            rho_lb = F(0)
        lb = F(K) - n * Lp + rho_lb - neg
        return lb, ub

    def is_cell(box_lo, box_hi):
        for (e, r, U) in A:
            lo, hi = Lminmax(box_lo, box_hi, e, r, U)
            if lo != hi and (lo.numerator // lo.denominator) != (hi.numerator // hi.denominator):
                return False
            # also if hi is integer boundary and lo < hi -> floor may jump
            if hi.denominator == 1 and lo < hi:
                return False
        return True

    stack = [(start_lo, start_hi)]
    worst = None
    count = 0
    maxboxes = 200000
    while stack:
        lo, hi = stack.pop()
        count += 1
        if count % 20000 == 0 and verbose:
            print(f"    boxes={count} stack={len(stack)} worst={float(worst)} widths={[float(hi[i]-lo[i]) for i in range(n)]}", flush=True)
        lb, ub = box_lb(lo, hi)
        if worst is None or lb < worst:
            worst = lb
        if lb >= 0:
            continue
        if is_cell(lo, hi):
            # exact floor pattern; check exact LB with rho_lb
            a_lo = lo[n - 1]
            rho_lb = max(F(1), a_lo * n) if a_lo > 0 else F(0)
            exact_N = {j: 0 for j in negjs}
            for (e, r, U) in A:
                l, h = Lminmax(lo, hi, e, r, U)
                j = l.numerator // l.denominator
                # floor constant on cell
                if j in exact_N and l < j + 1:
                    exact_N[j] += 1
            neg = sum((-(n * (7 - j) - 7)) * exact_N[j] for j in negjs)
            val = F(K) - n * Lp + rho_lb - neg
            if val < 0:
                return False, val, (lo, hi, exact_N)
            continue
        # split widest coordinate
        widths = [hi[i] - lo[i] for i in range(n)]
        i = max(range(n), key=lambda k: widths[k])
        mid = (lo[i] + hi[i]) / 2
        lo2 = list(lo); lo2[i] = mid
        hi2 = list(hi); hi2[i] = mid
        stack.append((list(lo), hi2))
        stack.append((lo2, list(hi)))
        if count > maxboxes:
            return None, worst, None
    return True, worst, count


if __name__ == '__main__':
    import sys, itertools, time
    which_n = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    for levels in itertools.combinations_with_replacement(range(1, 6), which_n - 1):
        t0 = time.time()
        ok, worst, cnt = solve_profile(list(levels), which_n, verbose=True)
        print(f"n={which_n} levels={levels} Lp={sum(u-1 for u in levels)}: ok={ok} worst_lb={worst} boxes={cnt} ({time.time()-t0:.1f}s)", flush=True)

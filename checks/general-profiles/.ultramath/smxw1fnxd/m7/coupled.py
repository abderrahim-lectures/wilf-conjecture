#!/usr/bin/env python3
"""Exact coupled-offset relaxation at q=7 (branch-and-bound over dyadic boxes +
exact Fraction simplex LP on beta_{j,r} with Macaulay constraints).

Variables beta_{j,r} for 2<=r<=j<=7 (21 vars). Constraints:
  beta_{j,r} <= cap_{j,r} (cap from multiset floors in the box),
  r h_r^(w) <= (h_1^(w)+r-1) h_{r-1}^(w)  (Macaulay; h_1 fixed by profile),
  beta >= 0.
Objective Q = sum_{j,r} (n(7-j)-7) beta_{j,r}.
Bound: S >= K_7(n) - n L_p + rho_lb(box) + Qmin(caps(box)),
rho_lb = max(1, n*a_lo) if a_lo>0 else 0.
"""
from fractions import Fraction
from math import comb
from itertools import combinations_with_replacement
import sys

Q = 7
VARS = [(j, r) for r in range(2, Q + 1) for j in range(r, Q + 1)]  # 2<=r<=j<=7
VIDX = {v: i for i, v in enumerate(VARS)}
NV = len(VARS)


def K7(n):
    return n * (n - 1) * 6 + comb(n + 5, 6) - n * n


def build_multisets(levels, rmax=7):
    """All multisets of size 2..rmax over the indexed generators; return list of
    (e_tuple, r, U)."""
    nl = len(levels)
    out = []

    def rec(i, rem, es, r, U):
        if i == nl:
            if 2 <= r <= rmax:
                out.append((tuple(es), r, U))
            return
        for e in range(rem + 1):
            rec(i + 1, rem - e, es + [e], r + e, U + levels[i] * e)
    # generate for each total size r
    for r in range(2, rmax + 1):
        rec(0, r, [], 0, 0)
    return out


def simplex_exact(c, A, b):
    """min c.x s.t. A x <= b, x >= 0, with integer data and b >= 0.
    Returns (optimal value as Fraction, solution list)."""
    m = len(A)
    n = len(c)
    # tableau: rows 0..m-1: A x + s = b ; last row: reduced costs (maximize -c)
    T = [[Fraction(A[i][j]) for j in range(n)] + [Fraction(1) if k == i else Fraction(0) for k in range(m)] + [Fraction(b[i])] for i in range(m)]
    obj = [Fraction(c[j]) for j in range(n)] + [Fraction(0)] * m + [Fraction(0)]
    basis = [n + i for i in range(m)]
    ncols = n + m
    while True:
        # Bland: entering smallest index with obj[j] < 0
        enter = -1
        for j in range(ncols):
            if obj[j] < 0:
                enter = j
                break
        if enter == -1:
            break
        # ratio test
        leave = -1
        best = None
        for i in range(m):
            a = T[i][enter]
            if a > 0:
                q = T[i][ncols] / a
                if best is None or q < best or (q == best and basis[i] < basis[leave]):
                    best = q
                    leave = i
        if leave == -1:
            return None, None  # unbounded
        piv = T[leave][enter]
        row = T[leave]
        T[leave] = [v / piv for v in row]
        for i in range(m):
            if i != leave and T[i][enter] != 0:
                f = T[i][enter]
                T[i] = [T[i][j] - f * T[leave][j] for j in range(ncols + 1)]
        if obj[enter] != 0:
            f = obj[enter]
            obj = [obj[j] - f * T[leave][j] for j in range(ncols + 1)]
        basis[leave] = enter
    x = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = T[i][ncols]
    return -obj[ncols], x


def lp_min(n, levels, caps):
    """caps: dict (j,r)->int. Returns Fraction Qmin."""
    c = [n * (7 - j) - 7 for (j, r) in VARS]
    A = []
    b = []
    for k, (j, r) in enumerate(VARS):
        row = [0] * NV
        row[k] = 1
        A.append(row)
        b.append(caps.get((j, r), 0))
    # Macaulay: r h_r^(w) - (h1[w] + r - 1) h_{r-1}^(w) <= 0
    # h1[w] = #{i: u_i <= w}
    for r in range(2, 8):
        for w in range(1, 8 - r + 1):
            h1 = sum(1 for u in levels if u <= w)
            row = [0] * NV
            any_ = False
            for k, (j, rr) in enumerate(VARS):
                if rr == r and r <= j <= min(7, r + w - 1):
                    row[k] += r
                    any_ = True
                if rr == r - 1 and (r - 1) <= j <= min(7, (r - 1) + w - 1):
                    row[k] -= (h1 + r - 1)
                    any_ = True
            bb = 0
            if r == 2:
                bb = (h1 + 1) * h1
                # move constant to RHS: 2 h_2^(w) <= (h1+1) h1
            if any_ or bb:
                A.append(row)
                b.append(bb)
    return simplex_exact(c, A, b)[0]


def solve_profile(levels, n, maxboxes=300000, verbose=False):
    levels = sorted(levels)
    nl = len(levels)
    Lp = sum(u - 1 for u in levels)
    K = K7(n)
    Ms = build_multisets(levels)
    # precompute sums e for speed
    E = [m[0] for m in Ms]
    R = [m[1] for m in Ms]
    U = [m[2] for m in Ms]
    NM = len(Ms)
    # box: integer bounds with common denominator D: coords 0..nl-1: v_i; nl: alpha
    D = 2
    Lo = [0] * (nl + 1)
    Hi = [D] * (nl + 1)
    stack = [(Lo, Hi, D)]
    count = 0
    worst = None
    while stack:
        Lo, Hi, D = stack.pop()
        count += 1
        if count > maxboxes:
            return None, worst, count
        # floor bounds for each multiset
        caps = {}
        # quick: compute floorLmin and floorLmax
        zlist = []
        for idx in range(NM):
            e = E[idx]; r = R[idx]; u = U[idx]
            num_min = u * D - (r - 1) * Hi[nl]
            num_max = u * D - (r - 1) * Lo[nl]
            for i in range(nl):
                if e[i]:
                    num_min += e[i] * Lo[i]
                    num_max += e[i] * Hi[i]
            fl_min = num_min // D
            fl_max = num_max // D
            zlist.append((fl_min, fl_max, r))
            if fl_min == fl_max and 2 <= fl_min <= 7:
                caps[(fl_min, r)] = caps.get((fl_min, r), 0) + 1
            elif fl_min < fl_max:
                for j in range(max(2, fl_min), min(7, fl_max) + 1):
                    caps[(j, r)] = caps.get((j, r), 0) + 1
        qmin = lp_min(n, levels, caps)
        a_lo = Fraction(Lo[nl], D)
        rho_lb = max(Fraction(1), a_lo * n) if a_lo > 0 else Fraction(0)
        lb = Fraction(K) - n * Lp + rho_lb + qmin
        if worst is None or lb < worst:
            worst = lb
        if lb >= 0:
            continue
        is_cell = all(fmn == fmx for (fmn, fmx, r) in zlist)
        if is_cell:
            return False, lb, (count, levels, caps)
        # small-box pattern enumeration: each straddling M has fl_max - fl_min <= 1
        strad = [(idx, zlist[idx][0], zlist[idx][2]) for idx in range(NM) if zlist[idx][0] < zlist[idx][1]]
        if len(strad) <= 8 and all(zlist[idx][1] - zlist[idx][0] <= 1 for idx, _, _ in strad):
            s = len(strad)
            best_lp = None
            base = {}
            for idx in range(NM):
                fmn, fmx, r = zlist[idx]
                if fmn == fmx and 2 <= fmn <= 7:
                    base[(fmn, r)] = base.get((fmn, r), 0) + 1
            for mask in range(1 << s):
                cp = dict(base)
                for k2, (idx, fmn, r) in enumerate(strad):
                    j = fmn + ((mask >> k2) & 1)
                    if 2 <= j <= 7:
                        cp[(j, r)] = cp.get((j, r), 0) + 1
                v = lp_min(n, levels, cp)
                if best_lp is None or v < best_lp:
                    best_lp = v
            lb2 = Fraction(K) - n * Lp + rho_lb + best_lp
            if worst is None or lb2 < worst:
                worst = lb2
            if lb2 >= 0:
                continue
            return False, lb2, (count, levels, 'patternexh')
        # split: choose coordinate maximizing width * impact
        widths = [Hi[i] - Lo[i] for i in range(nl + 1)]
        i = max(range(nl + 1), key=lambda k: widths[k])
        if (Lo[i] + Hi[i]) % 2 != 0:
            Lo2 = [2 * x for x in Lo]; Hi2 = [2 * x for x in Hi]; D2 = 2 * D
            Lo, Hi, D = Lo2, Hi2, D2
        mid = (Lo[i] + Hi[i]) // 2
        loA = Lo[:]; hiA = Hi[:]; hiA[i] = mid
        loB = Lo[:]; hiB = Hi[:]; loB[i] = mid
        stack.append((loA, hiA, D))
        stack.append((loB, hiB, D))
        if verbose and count % 5000 == 0:
            print(f"   boxes={count} stack={len(stack)} lb={float(lb):.2f} worst={float(worst):.2f}", flush=True)
    return True, worst, count


if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    lim = int(sys.argv[2]) if len(sys.argv) > 2 else 100000
    allok = True
    for levels in combinations_with_replacement(range(1, 6), n - 1):
        ok, worst, cnt = solve_profile(list(levels), n, maxboxes=lim)
        print(f"n={n} levels={levels}: ok={ok} worst_lb={None if worst is None else float(worst):.3f} boxes={cnt}", flush=True)
        if not ok:
            allok = False
    print("ALL OK" if allok else "SOME FAILED")

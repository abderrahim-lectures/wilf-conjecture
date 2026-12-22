#!/usr/bin/env python3
"""Exact verifier for direction d7 (smxy1odnb/m1): band-polytope extremization,
realizability gap, and D-stratified concentrated bounds.

All assertions use Python integers or fractions.Fraction only.
Floating point is never used in any assertion.
"""
import json
import os
from fractions import Fraction
from math import comb, gcd

HERE = os.path.dirname(os.path.abspath(__file__))


# ----------------------------- basic formulas -----------------------------

def B(r, n):
    return comb(n + r - 2, r)


def H(k, n):
    return comb(n + k - 1, k)


def Dk(k, n):
    """D_k = H_k - n = sum_{r=2}^k B_r (with D_1 = 0)."""
    return H(k, n) - n


def Fk_direct_sum(q, n, k):
    """F_k from the tail-constant Boolean array t_r = max(1,q+2-2r,k+1-r)."""
    if k == 1:
        return n * (n - 1) * (q - 1)
    return n * (n - 1) * (q - 1) + sum(
        B(r, n) * (n * (max(1, q + 2 - 2 * r, k + 1 - r) - 1) - q)
        for r in range(2, k + 1)
    )


def Fk(q, n, k):
    """Closed form of Theorem 4.1 / homology-resolutions-3."""
    if k == 1:
        return n * (n - 1) * (q - 1)
    if 2 * k <= q + 1:
        return H(k, n) * (n * (q + 1 - 2 * k) + 2 * k - q) - n
    a = q + 1 - k
    return a * H(a, n) + (k - q) * H(k, n) - n


def Lq(q, n):
    return min(Fk(q, n, k) for k in range(1, q + 1))


def argmin_Fk(q, n):
    vals = [Fk(q, n, k) for k in range(1, q + 1)]
    m = min(vals)
    return m, [k + 1 for k, v in enumerate(vals) if v == m]


def Bqk(q, n, k):
    return (q - k) * (n * n - H(k, n))


def Bq(q, n):
    return min(Bqk(q, n, k) for k in range(1, q + 1))


def Phi(q, n):
    return n * n - comb(n + q - 2, q - 1)


def lower_hull(pts):
    """Vertices of the lower convex hull of rational points (x,y), x increasing."""
    pts = sorted(set((Fraction(x), Fraction(y)) for x, y in pts))
    hull = []
    for x, y in pts:
        while len(hull) >= 2:
            x1, y1 = hull[-2]
            x2, y2 = hull[-1]
            # slopes must strictly increase on the lower hull
            if (y2 - y1) * (x - x2) >= (y - y2) * (x2 - x1):
                hull.pop()
            else:
                break
        hull.append((x, y))
    return hull


def convex_min(pts, D):
    """Lower convex envelope of rational points (x,y), evaluated at Fraction D."""
    hull = lower_hull(pts)
    D = Fraction(D)
    for i in range(len(hull) - 1):
        x1, y1 = hull[i]
        x2, y2 = hull[i + 1]
        if x1 <= D <= x2:
            return y1 + (y2 - y1) * (D - x1) / (x2 - x1)
    return hull[0][1] if D <= hull[0][0] else hull[-1][1]


def point_on_lower_hull(pts, x, y):
    """True iff (x,y) lies on the lower convex hull of pts."""
    hull = lower_hull(pts)
    x, y = Fraction(x), Fraction(y)
    for i in range(len(hull) - 1):
        x1, y1 = hull[i]
        x2, y2 = hull[i + 1]
        if x1 <= x <= x2 and (y - y1) * (x2 - x1) == (y2 - y1) * (x - x1):
            return True
    return False


def L_tail_pts(q, n):
    return [(Dk(k, n), Fk(q, n, k)) for k in range(1, q + 1)]


def L_tail(q, n, D):
    return convex_min(L_tail_pts(q, n), Fraction(D))


def F_band(q, n, D):
    pts = [(Dk(k, n), Bqk(q, n, k)) for k in range(1, q + 1)]
    return convex_min(pts, Fraction(D))


def f_all_n2(q, D):
    R = D + 1
    return 2 * ((q + R - 1) // R) - D - 3 + gcd(q, R)


def F_conc_n2(q, D):
    """Exact minimum of F over concentrated depth-q semigroups with n=2, codim D."""
    R = D + 1
    if 2 * R <= q + 1:
        return q * (R + 1) - 2 * R * R
    return q - 2 * R + 1 + gcd(q - R, R - 1)


# -------------------- exact 2-variable feasibility test --------------------

def feasible_scalar_system(q, k):
    """Exact feasibility of: delta in (0,1], alpha in [0,1),
    m_r - 1 < r*delta + (r-1)*alpha <= m_r for r=2..k,
    where m_r = max(1, 2r-q, r-q+k).

    Fourier-Motzkin elimination using Fractions with strict/non-strict flags.
    Each inequality is a*x + b*y <= c with a flag strict (True = '<').
    """
    ineqs = []  # (a,b,c,strict) meaning a*d + b*al <= c (strict if flag)
    # delta > 0  -> -delta < 0
    ineqs.append((-1, 0, Fraction(0), True))
    ineqs.append((1, 0, Fraction(1), False))
    # alpha >= 0, alpha < 1
    ineqs.append((0, -1, Fraction(0), False))
    ineqs.append((0, 1, Fraction(1), True))
    for r in range(2, k + 1):
        m = max(1, 2 * r - q, r - q + k)
        # r*d + (r-1)*al <= m
        ineqs.append((r, r - 1, Fraction(m), False))
        # r*d + (r-1)*al > m-1  -> -(r)*d -(r-1)*al < -(m-1)
        ineqs.append((-r, -(r - 1), Fraction(-(m - 1)), True))

    # Eliminate alpha (coefficient b)
    pos = [z for z in ineqs if z[1] > 0]
    neg = [z for z in ineqs if z[1] < 0]
    zer = [z for z in ineqs if z[1] == 0]
    new = list(zer)
    for a1, b1, c1, s1 in pos:
        for a2, b2, c2, s2 in neg:
            # combine: multiply first by (-b2)>0, second by b1>0
            A = a1 * (-b2) + a2 * b1
            C = c1 * (-b2) + c2 * b1
            S = s1 or s2
            new.append((A, 0, C, S))
    # All constraints now on delta only: A*delta <= C
    lo = Fraction(0)
    lo_strict = True  # delta > 0
    hi = Fraction(1)
    hi_strict = False  # delta <= 1
    for A, b, C, S in new:
        assert b == 0
        if A > 0:
            v = C / A
            if v < hi or (v == hi and S):
                hi = v
                hi_strict = S
        elif A < 0:
            v = C / A
            if v > lo or (v == lo and S):
                lo = v
                lo_strict = S
        else:
            if (S and not (0 < C)) or ((not S) and not (0 <= C)):
                return False
    if lo < hi:
        return True
    if lo > hi:
        return False
    return (not lo_strict) and (not hi_strict)


# ------------------------- Apéry-set construction -------------------------

def build_X(q, m, rho, u, R):
    c = q * m - rho
    X = [None] * m
    X[0] = 0
    resid = {}
    for r in range(1, R + 1):
        val = r * u
        res = val % m
        assert res not in resid, ("residue collision", q, m, rho, u, R, r)
        resid[res] = val
    for res, val in resid.items():
        X[res] = val
    for res in range(m):
        if X[res] is None:
            X[res] = c + ((res - c) % m)
    return X, c


def invariants_from_X(m, rho, q, X):
    c = q * m - rho
    assert max(X) == c + m - 1, ("conductor mismatch", m, rho, q)
    wmap = {x % m: x for x in X}
    assert len(wmap) == m
    for x in X:
        for y in X:
            s = x + y
            assert s >= wmap[s % m], ("Apery closure fails", x, y)
    maxX = max(X)
    sums = set()
    for x in X:
        if x == 0:
            continue
        for y in X:
            if y == 0:
                continue
            s = x + y
            if s <= maxX:
                sums.add(s)
    P = sorted([m] + [x for x in X if x != 0 and x not in sums])
    n = sum(1 for p in P if p < c)
    e = len(P)
    pj = [0] * (q + 1)
    for p in P:
        pj[(p + rho) // m] += 1
    Lp = sum((j - 1) * pj[j] for j in range(1, q))
    pq = sum(1 for p in P if p >= c)
    dq = m - pq
    Lsize = sum(max(0, q - (x + rho) // m) for x in X)
    W0 = n * Lsize - q * dq + rho
    W = e * Lsize - c
    F = W0 - rho + n * Lp
    D = m - e
    return dict(m=m, c=c, q=q, rho=rho, n=n, e=e, D=D, P=P, pj=pj,
                Lp=Lp, Lsize=Lsize, W0=W0, W=W, F=F, pq=pq)


def n2_params(q, R):
    """Explicit parameters (m,z,rho,u) for the extremal concentrated n=2 family."""
    if 2 * R <= q + 1:
        m0 = (R + 1) * (R + 2)
        z0 = R * (R + 2)
        rho0 = R + 1
    elif R == q:
        m0 = 2 * q
        z0 = 1
        rho0 = 0
    else:
        L = q - R
        M = R * (R - 1) + 1
        m0 = (R - 1) * M
        z0 = L * M - (R - 1)
        rho0 = (R - 1 - L) * M
    lam = 2
    m = lam * m0
    z = lam * z0
    rho = lam * rho0
    u = m + z
    return m, z, rho, u


def rho_s_num_den(q, n, s):
    """rho_s = B*(q-sn)*(s+1) / (n^2*A*(n+q-s-1)), A=binom(n+s,s), B=binom(n+q-s-1,n-1)."""
    A = comb(n + s, s)
    B = comb(n + q - s - 1, n - 1)
    return B * (q - s * n) * (s + 1), n * n * A * (n + q - s - 1)


def main():
    cert = {}
    counts = {k: 0 for k in [
        "Fk_formula", "tail_dominates", "minimizer_3k", "rho_S",
        "scalar_middle_infeasible", "families", "brute_n2", "comparisons",
        "ties", "n3_ties", "n2_enumeration", "CL_samples"]}

    # 1. Fk closed form vs direct threshold sum; D_k hockey stick
    for q in range(4, 15):
        for n in range(2, 9):
            assert Dk(1, n) == 0
            for k in range(1, q + 1):
                assert Fk(q, n, k) == Fk_direct_sum(q, n, k), (q, n, k)
                counts["Fk_formula"] += 1
            for k in range(2, q + 1):
                assert Dk(k, n) - Dk(k - 1, n) == B(k, n)
    # 1b. Lemma 3.1 boundary inequalities (finite grid backing the analytic proof)
    for m in range(4, 41):
        for n in range(3, 2 * m):
            Hm = comb(n + m - 1, m)
            H2 = comb(n + 2 * m - 2, 2 * m - 1)
            assert Hm > n * n + n
            assert H2 > (n - 1) * Hm
            assert Fk(2 * m, n, m + 1) > Phi(2 * m, n)
            counts["Fk_formula"] += 1
    # 2. Lower convex envelope: definition, hull interpolation, dominance checks
    hull_eq_checks = 0
    hull_strict_checks = 0
    hull_interp_checks = 0
    for q in range(5, 17):
        for n in range(2, min(q, 6) + 1):
            L = Lq(q, n)
            dmax = Dk(q, n)
            pts = L_tail_pts(q, n)
            hull = lower_hull(pts)
            testDs = set(range(0, min(dmax, 60) + 1))
            testDs.update(Dk(k, n) for k in range(1, q + 1))
            for D in sorted(testDs):
                if D > dmax:
                    continue
                lt = L_tail(q, n, D)
                fb = F_band(q, n, D)
                assert lt >= L
                assert lt >= fb
                counts["tail_dominates"] += 1
            # exact piecewise-linear interpolation holds only between hull vertices
            for i in range(len(hull) - 1):
                x1, y1 = hull[i]
                x2, y2 = hull[i + 1]
                for D in range(int(x1), int(x2) + 1):
                    val = y1 + (y2 - y1) * (Fraction(D) - x1) / (x2 - x1)
                    assert L_tail(q, n, D) == val
                    hull_interp_checks += 1
            # at a knot D_k: L_tail(D_k) == F_k iff the point lies on the hull
            for k in range(1, q + 1):
                dk = Dk(k, n)
                fk = Fk(q, n, k)
                lt = L_tail(q, n, dk)
                assert lt <= fk
                on_hull = point_on_lower_hull(pts, dk, fk)
                assert (lt == fk) == on_hull, (q, n, k, dk, fk, lt, on_hull)
                if on_hull:
                    hull_eq_checks += 1
                else:
                    hull_strict_checks += 1
                assert F_band(q, n, dk) <= Bqk(q, n, k)
    cert["x_tail_dominates_checked"] = counts["tail_dominates"]
    cert["hull_interpolation_checked"] = hull_interp_checks
    cert["hull_knot_equal_checks"] = hull_eq_checks
    cert["hull_knot_strict_checks"] = hull_strict_checks
    # explicit counterexample to naive interpolation at every knot:
    # (q,n)=(8,2), k=2 has D_2=1, F_2=16, but the hull value is 52/5
    assert Dk(2, 2) == 1 and Fk(8, 2, 2) == 16
    assert L_tail(8, 2, 1) == Fraction(52, 5)
    assert not point_on_lower_hull(L_tail_pts(8, 2), Dk(2, 2), Fk(8, 2, 2))
    cert["non_hull_knot_example"] = {
        "q": 8, "n": 2, "k": 2, "D_k": 1, "F_k": 16,
        "L_tail": str(L_tail(8, 2, 1)),
    }
    # corrected strict comparison example (q,D)=(7,1)
    assert F_band(7, 2, 1) == 5
    assert L_tail(7, 2, 1) == Fraction(17, 2)
    assert F_conc_n2(7, 1) == 13
    cert["strict_chain_example"] = {
        "q": 7, "n": 2, "D": 1, "F_band": 5,
        "L_tail": str(L_tail(7, 2, 1)), "F_conc": 13,
    }
    # 3. Minimizer location 3k* >= 2q+2 for all strict pairs q<=150, n<q
    strict_count = 0
    tie_list = []
    for q in range(8, 151):
        for n in range(2, q):
            m, ks = argmin_Fk(q, n)
            assert m == Lq(q, n)
            if m < Phi(q, n):
                strict_count += 1
                for k in ks:
                    assert 3 * k >= 2 * q + 2, (q, n, k, m, Phi(q, n))
                    assert k <= q - 2
                    counts["minimizer_3k"] += 1
                if len(ks) > 1:
                    tie_list.append((q, n, m, ks))
    cert["strict_pairs_q_le_150"] = strict_count
    cert["ties_strict_q_le_150"] = tie_list
    # all ties (including non-strict) for n>=3, q<=200
    ties_n3plus = []
    for q in range(8, 201):
        for n in range(3, q):
            m, ks = argmin_Fk(q, n)
            if len(ks) > 1:
                ties_n3plus.append((q, n, m, ks))
    assert ties_n3plus == [(16, 4, -1544, [12, 13])]
    cert["ties_n3plus_q_le_200"] = ties_n3plus
    # direct tie equation scan rho_s=1 for 3<=n<=q-1, q<=200
    tie_rho = []
    for q in range(8, 201):
        for n in range(3, q):
            S = (q - 2) // 3
            for s in range(1, S + 1):
                num, den = rho_s_num_den(q, n, s)
                if num == den:
                    tie_rho.append((q, n, s))
    assert tie_rho == [(16, 4, 3)]
    cert["rho_ties_n3plus_q_le_200"] = tie_rho
    # extended tie scan for fixed n=4,5,6,7 by exact binary search in rho_s
    def cmp_rho1(q, n, s):
        num, den = rho_s_num_den(q, n, s)
        return (num > den) - (num < den)

    def tie_s_fixed_n(q, n):
        S = min((q - 2) // 3, (q - 1) // n)
        if S < 1:
            return None
        c1 = cmp_rho1(q, n, 1)
        if c1 == 0:
            return 1
        if c1 < 0:
            return None
        cS = cmp_rho1(q, n, S)
        if cS > 0:
            return None
        if cS == 0:
            return S
        lo, hi = 1, S
        while hi - lo > 1:
            mid = (lo + hi) // 2
            c = cmp_rho1(q, n, mid)
            if c > 0:
                lo = mid
            elif c < 0:
                hi = mid
            else:
                return mid
        return None

    ext_ties = []
    for n, Q in [(4, 3001), (5, 1201), (6, 1201), (7, 1201)]:
        for q in range(8, Q):
            s = tie_s_fixed_n(q, n)
            if s is not None:
                ext_ties.append((q, n, s))
    assert ext_ties == [(16, 4, 3)]
    cert["extended_fixed_n_tie_scan"] = ext_ties
    # n=3 no ties for q<=300 by exact discriminant argument (verified as integers)
    for q in range(8, 301):
        for s in range(1, q):
            # tie equation for n=3: (q-s+1)(q-3s) == 3(s+3)(s+2)
            lhs = (q - s + 1) * (q - 3 * s)
            rhs = 3 * (s + 3) * (s + 2)
            assert lhs != rhs, (q, s)
            counts["n3_ties"] += 1
    # 4. rho_S < 1 at S = floor((q-2)/3) for 2<=n<=q-1, q<=200
    for q in range(8, 201):
        S = (q - 2) // 3
        for n in range(2, q):
            num, den = rho_s_num_den(q, n, S)
            assert num < den, (q, n, S, num, den)
            counts["rho_S"] += 1
    # also check n>=4 finite q<=19 explicitly recorded
    finite = []
    for q in range(8, 20):
        S = (q - 2) // 3
        for n in range(4, q):
            num, den = rho_s_num_den(q, n, S)
            assert num < den
            finite.append((q, n, S, num < den))
    cert["rho_S_finite_cases"] = finite
    # 5. Scalar system exact infeasibility in the middle range
    scalar_checked = 0
    for q in range(8, 31):
        for k in range(q // 2 + 2, q - 1):
            assert not feasible_scalar_system(q, k), (q, k)
            scalar_checked += 1
    # also in the check range where q//2+2 <= q-2
    for q in range(8, 201):
        for k in range(q // 2 + 2, q - 1):
            r0 = q - k + 1
            J = 2 * k - q - 1
            assert r0 >= 3 and J >= 2
            # (r0-1)*(1-1/J) >= 1, strict unless r0=3,J=2 where delta>0
            assert Fraction(r0 - 1) * Fraction(J - 1, J) >= 1
            counts["scalar_middle_infeasible"] += 1
    cert["scalar_FM_checked"] = scalar_checked
    cert["scalar_analytic_rows_checked"] = counts["scalar_middle_infeasible"]

    # 6. Explicit concentrated n=2 families (Apery set reconstruction)
    fam_count = 0
    for q in range(4, 13):
        for R in range(2, q + 1):
            m, z, rho, u = n2_params(q, R)
            X, c = build_X(q, m, rho, u, R)
            inv = invariants_from_X(m, rho, q, X)
            assert inv["q"] == q and inv["D"] == R - 1
            assert inv["n"] == 2 and inv["Lp"] == 0
            assert inv["F"] == F_conc_n2(q, R - 1), (q, R, inv["F"])
            # dehomogenized level formula check
            t = Fraction(z, m)
            al = Fraction(rho, m)
            assert 0 < t and t + al < 1
            for r in range(1, R + 1):
                jr = r + ((r * t + al).__floor__())
                if r >= 2:
                    assert jr == (r * u + rho) // m
            fam_count += 1
    cert["explicit_n2_families_checked"] = fam_count
    # 7. Brute force optimization over rational (t,alpha) for q<=9
    brute_count = 0
    for q in range(4, 10):
        for R in range(2, q + 1):
            best = None
            N = 90
            for a in range(1, N):
                t = Fraction(a, N)
                for b in range(0, N):
                    al = Fraction(b, N)
                    if al >= 1 - t:
                        continue
                    js = [r + ((r * t + al).__floor__()) for r in range(1, R + 1)]
                    if js[-1] > q:
                        continue
                    Jsum = sum(js[1:])
                    F = 2 * (q - 1) + (R - 1) * q - 2 * Jsum
                    if best is None or F < best:
                        best = F
            assert best == F_conc_n2(q, R - 1), (q, R, best, F_conc_n2(q, R - 1))
            brute_count += 1
    cert["brute_rational_grid_checked"] = brute_count

    # 8. Comparisons: F_band <= L_tail <= F_conc, and f_all_n2 <= F_conc
    strict_examples = []
    for q in range(4, 41):
        for D in range(1, q):
            fc = F_conc_n2(q, D)
            lt = L_tail(q, 2, D)
            fb = F_band(q, 2, D)
            fa = f_all_n2(q, D)
            assert fb <= lt <= fc, (q, D, fb, lt, fc)
            assert fa <= fc, (q, D, fa, fc)
            if fb < lt:
                strict_examples.append(("band_tail", q, D, fb, lt))
            if lt < fc:
                strict_examples.append(("tail_conc", q, D, lt, fc))
            counts["comparisons"] += 1
    cert["comparison_strict_examples"] = strict_examples[:12]
    cert["comparison_strict_counts"] = {
        "band_tail": sum(1 for z in strict_examples if z[0] == "band_tail"),
        "tail_conc": sum(1 for z in strict_examples if z[0] == "tail_conc"),
    }
    # 9. Minimum over D of F_conc_n2 equals 4-q at D=q-2 (plus D=q-1 q=4)
    for q in range(4, 201):
        vals = {D: F_conc_n2(q, D) for D in range(1, q)}
        mn = min(vals.values())
        assert mn == 4 - q, (q, mn)
        arg = sorted(D for D, v in vals.items() if v == mn)
        if q == 4:
            assert arg == [2, 3]
        else:
            assert arg == [q - 2], (q, arg)
    # 10. L_q(2) attainment sets via formula
    Lq2_attain = {}
    for q in range(4, 101):
        L2 = Lq(q, 2)
        assert L2 == -((q - 2) * (q - 2) // 8)
        att = [D for D in range(1, q) if F_conc_n2(q, D) == L2]
        if q <= 8:
            assert att == ([2, 3] if q == 4 else [q - 2]), (q, att)
        else:
            assert att == [], (q, att)
        Lq2_attain[q] = att
    cert["Lq2_attainment"] = {str(k): v for k, v in Lq2_attain.items() if k <= 12}

    # 11. Small exact enumeration of concentrated n=2 semigroups via Apery sets
    # Every such semigroup is <m,u> union [c,inf), m>=2, c=qm-rho, u=m+z.
    enum_checked = 0
    for q in range(4, 8):
        for m in range(2, 8):
            for rho in range(0, m):
                c = q * m - rho
                for z in range(1, m - rho):
                    u = m + z
                    # Apery set of <m,u> union [c,inf)
                    X = [None] * m
                    for r in range(m):
                        bestv = c + ((r - c) % m)
                        for b in range(0, m):
                            val = b * u
                            if val % m == r and val < bestv:
                                bestv = val
                        X[r] = bestv
                    # verify it is an Apery set and compute invariants fast
                    try:
                        wmap = {x % m: x for x in X}
                        if len(wmap) != m:
                            continue
                        ok = True
                        for x in X:
                            for y in X:
                                if x + y < wmap[(x + y) % m]:
                                    ok = False
                                    break
                            if not ok:
                                break
                        if not ok:
                            continue
                        maxX = max(X)
                        sums = set()
                        for x in X:
                            if x == 0:
                                continue
                            for y in X:
                                if y == 0:
                                    continue
                                s = x + y
                                if s <= maxX:
                                    sums.add(s)
                        P = sorted([m] + [x for x in X if x != 0 and x not in sums])
                        n = sum(1 for p in P if p < c)
                        if n != 2:
                            continue
                        pj = [0] * (q + 1)
                        for p in P:
                            lev = (p + rho) // m
                            if 1 <= lev <= q:
                                pj[lev] += 1
                        Lp = sum((j - 1) * pj[j] for j in range(1, q))
                        if Lp != 0:
                            continue  # not concentrated
                        e = len(P)
                        D = m - e
                        if not (1 <= D <= q - 1):
                            continue
                        pq = sum(1 for p in P if c <= p < c + m)
                        dq = m - pq
                        Lsize = sum(max(0, q - (x + rho) // m) for x in X)
                        W0 = n * Lsize - q * dq + rho
                        F = W0 - rho + n * Lp
                        assert F >= F_conc_n2(q, D), (q, m, rho, z, F, F_conc_n2(q, D))
                        # Conjecture L for these samples (F >= L_q(n), n=2)
                        assert F >= Lq(q, 2)
                        enum_checked += 1
                    except (ZeroDivisionError, KeyError):
                        continue
    cert["n2_concentrated_small_enumeration_checked"] = enum_checked
    counts["families"] = fam_count
    counts["brute_n2"] = brute_count
    counts["n2_enumeration"] = enum_checked
    counts["CL_samples"] = enum_checked
    cert["counts"] = counts
    cert["status"] = "ALL EXACT CHECKS PASSED"
    with open(os.path.join(HERE, "certificate.json"), "w") as f:
        json.dump(cert, f, indent=1, sort_keys=True, default=str)
    print(cert["status"])
    print("counts:", json.dumps(counts, sort_keys=True))
    print("families:", fam_count, "brute:", brute_count,
          "enum n2 concentrated:", enum_checked)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Exact verifier for m8 (Goal 2, shifted-family residual range).

All assertions use exact Python integers / Fractions only.
No floating point appears in any certificate assertion.
"""
from fractions import Fraction
from math import comb, gcd
from itertools import combinations
import json, sys

CERT = {}

def sumset_sizes(B, R):
    """Exact bitset computation of b_r=|rB| for 0<=r<=R."""
    mask = 1
    bs = [1]
    for _ in range(1, R + 1):
        nm = 0
        for b in B:
            nm |= mask << b
        mask = nm
        bs.append(mask.bit_count())
    return bs

def Bcomb(n, r):
    return comb(n + r - 2, r)

def T(q, D):
    return 2 * ((q * q - 3 * q + 3) * D + q - 1)

# ----------------------------------------------------------------------
# 1. Basic exact identities and 3-element sumset formula
# ----------------------------------------------------------------------
def check_identities_and_n4_formula():
    rows = 0
    # identity R=(q+1)d_q-n*l = C0+sum c_r b_r and ratio monotonicity
    for D in range(2, 8):
        rest = list(range(1, D))
        for k in range(0, len(rest) + 1):
            for combi in combinations(rest, k):
                B = (0,) + combi + (D,)
                n = len(B) + 1
                if n < 4:
                    continue
                for q in range(4, 9):
                    bs = sumset_sizes(B, q - 1)
                    dq = 1 + sum(bs[1:q])
                    ell = 1 + (q - 1) * n + sum((q - r - 1) * bs[r] for r in range(2, q - 1))
                    R1 = (q + 1) * dq - n * ell
                    C0 = n * q - (q - 1) * n * n
                    R2 = C0 + sum((q + 1 - n * (q - r - 1)) * bs[r] for r in range(2, q))
                    assert R1 == R2, (B, q, R1, R2)
                    # condensed Macaulay ratio inequality
                    for r in range(2, q):
                        assert r * bs[r] <= (n + r - 2) * bs[r - 1], (B, q, r)
                    rows += 1
    CERT["identity_and_ratio_rows"] = rows

    # exact 3-element sumset formula for coprime a,D
    rows3 = 0
    for D in range(2, 26):
        for a in range(1, D):
            if gcd(a, D) != 1:
                continue
            B = (0, a, D)
            maxr = 2 * D + 2
            bs = sumset_sizes(B, maxr)
            for r in range(1, maxr + 1):
                if r <= D - 1:
                    want = comb(r + 2, 2)
                else:
                    want = r * D + 1 - comb(D - 1, 2)
                assert bs[r] == want, (D, a, r, bs[r], want)
                rows3 += 1
    CERT["n4_primitive_sumset_formula_checks"] = rows3

# ----------------------------------------------------------------------
# 2. n=4 exact inequality R<T
# ----------------------------------------------------------------------
def R_n4_direct(q, D):
    """Formula for n=4, primitive diameter D (union of both regimes)."""
    assert D >= 2 and q >= 4
    C0 = 16 - 12 * q
    val = C0
    for r in range(2, q):
        if r <= D - 1:
            br = comb(r + 2, 2)
        else:
            br = r * D + 1 - comb(D - 1, 2)
        val += (4 * r - 3 * q + 5) * br
    return val

def R_n4_poly_Dltq(q, D):
    # exact rational polynomial (denominator 6) valid for D<q
    num = (D**4 - 3 * D**3 * q - D**3 + 3 * D**2 * q**2 - 4 * D**2
           - D * q**3 + 3 * D * q**2 + 10 * D * q + 4 * D - 96)
    # R = -num/6 from symbolic derivation; check against direct below
    return Fraction(num, 6)

def check_n4_inequality():
    checks = 0
    min_margin = None
    for q in range(4, 61):
        for D in range(2, 81):
            R = R_n4_direct(q, D)
            t = T(q, D)
            assert R < t, (q, D, R, t)
            if D < q:
                # use s=q-D >=1 polynomial; also verify R formula
                s = q - D
                Rpoly = R_n4_poly_Dltq(q, D)
                assert Rpoly == R, (q, D, Rpoly, R)
                # M = 6(T-R) expressed in D,s
                M = (10 * D**3 + (18 * s - 42) * D**2
                     + (s**3 + 9 * s**2 - 46 * s + 44) * D + 12 * s + 84)
                assert M == 6 * (t - R), (q, D, M, 6 * (t - R))
                assert M > 0
            else:
                # D>=q: R is independent of D, margin at D=q
                Rc = Fraction(q**3 + 3 * q**2 + 2 * q - 48, 3)
                assert Rc == R
                marg = Fraction(5 * q**3 - 21 * q**2 + 22 * q + 42, 3)
                assert marg == T(q, q) - R and marg > 0
            m = t - R
            if min_margin is None or m < min_margin:
                min_margin = m
            checks += 1
    CERT["n4_inequality_rows"] = checks
    CERT["n4_min_margin_checked_box"] = min_margin

# ----------------------------------------------------------------------
# 3. q=4, n>=5
# ----------------------------------------------------------------------
def check_q4_n5():
    rows = 0
    min_margin = None
    for n in range(5, 201):
        C3 = comb(n + 1, 3)
        C0 = 4 * n - 3 * n * n
        for D in range(1, 81):
            # exact upper bound via b3 <= min(3D+1,C3), b2 >= max(2n-3, 3b3/(n+1))
            U = min(3 * D + 1, C3)
            b2low = max(Fraction(2 * n - 3), Fraction(3 * U, n + 1))
            Rub = Fraction(C0) + (5 - n) * b2low + 5 * U
            t = 14 * D + 6
            assert Rub < t, (n, D, Rub, t)
            if min_margin is None or t - Rub < min_margin:
                min_margin = t - Rub
            rows += 1
        # branch algebra checks (for the analytic proof)
        # Branch A: D <= ((2n-3)(n+1)-3)/9
        Dmax_num = (2 * n - 3) * (n + 1) - 3
        # check M1 positive at the largest integer D with 9D <= Dmax_num
        Dmax = Dmax_num // 9
        if Dmax >= 1:
            M1 = 5 * n * n - 17 * n + 16 - Dmax
            assert M1 > 0, (n, Dmax, M1)
        # Branch B: slope and minimum
        if n >= 6:
            assert 8 * n - 46 > 0
        # exact positivity of the quadratic 43n^2-152n+150
        assert 43 * n * n - 152 * n + 150 > 0
        # Case II polynomial: 4n^3-13n+12 > 0
        assert 4 * n**3 - 13 * n + 12 > 0
    CERT["q4_n_ge_5_rows"] = rows
    CERT["q4_n_ge_5_min_margin_checked_box"] = min_margin
    CERT["q4_n_ge_5_n_range"] = "5..200, D=1..80"

# ----------------------------------------------------------------------
# 4. Main n>=5, q>=5 ratio argument and inequalities
# ----------------------------------------------------------------------
def S_formula(q, n):
    return 2 * comb(n + q - 2, q - 1) + n * (n * (q - 2) - q)

def check_main_ratio():
    rows = 0
    min_difference = None
    for q in range(5, 36):
        for n in range(5, q + 1):
            # direct sum S and closed form
            Sdir = 0
            for r in range(2, q):
                c = q + 1 - n * (q - r - 1)
                Sdir += c * Bcomb(n, r)
            S = S_formula(q, n)
            assert S == Sdir, (q, n, S, Sdir)
            B = Bcomb(n, q - 1)
            assert S <= (q + 1) * B, (q, n, S, (q + 1) * B)
            assert S > 0
            C0 = n * q - (q - 1) * n * n
            assert C0 < 0
            # slope inequality (q-1)S/B < 2(q^2-3q+3)
            assert Fraction((q - 1) * S, B) < 2 * (q * q - 3 * q + 3)
            for D in range(n - 2, 61):
                t = T(q, D)
                # U bound from proof, case u<=1 / u>=1
                lhs_num = (q - 1) * D + 1
                if lhs_num <= B:
                    U = Fraction(C0) + Fraction(S * lhs_num, B)
                else:
                    U = Fraction(C0 + S)
                assert U < t, (q, n, D, U, t)
                if min_difference is None or t - U < min_difference:
                    min_difference = t - U
                # also verify crude bound at D=n-2 used in proof
                if D == n - 2:
                    crude = C0 + (q + 1) * ((q - 1) * D + 1)
                    assert crude < t
                rows += 1
    CERT["main_ratio_bound_rows"] = rows
    CERT["main_ratio_min_margin_checked_box"] = str(min_difference)
    CERT["main_ratio_range"] = "q=5..35, n=5..q, D=n-2..60"

    # verify u_r=(rD+1)/B_r strictly decreasing for samples
    dec_rows = 0
    for D in range(2, 25):
        for q in range(5, 30):
            for n in range(5, q + 1):
                for r in range(2, q - 1):
                    ur = Fraction(r * D + 1, Bcomb(n, r))
                    ur1 = Fraction((r + 1) * D + 1, Bcomb(n, r + 1))
                    assert ur > ur1, (n, D, r)
                    dec_rows += 1
    CERT["u_r_decreasing_rows"] = dec_rows

# ----------------------------------------------------------------------
# 5. Exact brute counterexample scan and margins over small boxes
# ----------------------------------------------------------------------
def check_bruteforce_box():
    rows = 0
    min_F = None
    best = None
    for D in range(2, 9):
        rest = list(range(1, D))
        for k in range(1, len(rest) + 1):  # |B|=k+2>=3 -> n>=4
            for combi in combinations(rest, k):
                B = (0,) + combi + (D,)
                n = len(B) + 1
                for q in range(4, 9):
                    if not (q == 4 or (q >= 5 and n <= q)):
                        # for q>=5, n>=q+1 is prior v2 theorem; still could check but skip residual
                        if not (q == 4) and n > q:
                            continue
                    bs = sumset_sizes(B, q - 1)
                    dq = 1 + sum(bs[1:q])
                    ell = 1 + (q - 1) * n + sum(
                        (q - r - 1) * bs[r] for r in range(2, q - 1))
                    R = (q + 1) * dq - n * ell
                    if q == 4 and n == 4:
                        # residual includes n=4, q=4 too
                        pass
                    # minimal admissible parameters
                    K = (q - 2) * D + 1
                    assert K > max((q - 2) * D, D + 1) or D == 1
                    m = (q - 1) * (K + D) + 1
                    F = 2 * (m - K) - R
                    assert F == T(q, D) - R
                    assert F > 0, (B, q, D, R, F)
                    # check the actual R lies under the ratio bound (4.2)/(4.9)
                    if q >= 5 and n >= 5 and n <= q:
                        k = q - 1 - (q // n)
                        S = S_formula(q, n)
                        C0 = n * q - (q - 1) * n * n
                        lhs = (q - 1) * D + 1
                        Bqm = Bcomb(n, q - 1)
                        if lhs <= Bqm:
                            U = Fraction(C0) + Fraction(S * lhs, Bqm)
                        else:
                            U = Fraction(C0 + S)
                        assert Fraction(R) <= U < T(q, D), (B, q, D, R, U)
                    if min_F is None or F < min_F:
                        min_F = F
                        best = (q, n, D, B, R, F)
                    rows += 1
    CERT["bruteforce_residual_rows"] = rows
    CERT["bruteforce_min_F"] = min_F
    CERT["bruteforce_min_case"] = str(best)

# ----------------------------------------------------------------------
# 6. Direct shifted-family semigroup example
# ----------------------------------------------------------------------
def check_one_semigroup(B, q):
    n = len(B) + 1
    D = max(B)
    K = (q - 2) * D + 1
    m = (q - 1) * (K + D) + 1
    rho = m - 2 * K
    c = (q - 1) * m + 2 * K
    a = m + K
    gens = [m] + [a + b for b in B]
    limit = c + m
    reach = {0}
    changed = True
    while changed:
        changed = False
        for x in list(reach):
            for g in gens:
                y = x + g
                if y < limit and y not in reach:
                    reach.add(y)
                    changed = True
    Sset = set(reach)
    Sset.update(range(c, limit))
    L = sorted(x for x in Sset if x < c)
    ell = len(L)
    sums2 = set()
    pos = sorted(x for x in Sset if 0 < x < limit)
    for x in pos:
        for y in pos:
            if x + y < limit:
                sums2.add(x + y)
    prim = [x for x in pos if x not in sums2]
    pq = sum(1 for x in prim if c <= x < c + m)
    n_prim_below = sum(1 for x in prim if x < c)
    dq = m - pq
    W0 = n_prim_below * ell - q * dq + rho
    bs = sumset_sizes(B, q - 1)
    R = (q + 1) * (1 + sum(bs[1:q])) - n * (
        1 + (q - 1) * n + sum((q - r - 1) * bs[r] for r in range(2, q - 1)))
    assert n_prim_below == n, (B, q, n_prim_below, n)
    assert W0 + pq == 2 * (m - K) - R == T(q, D) - R, (B, q)
    return {
        "q": q, "B": list(B), "K": K, "m": m, "rho": rho, "c": c,
        "generators_before_tail": gens, "ell": ell, "n": n_prim_below,
        "p_q": pq, "d_q": dq, "R": R, "W0": W0, "W0_plus_pq": W0 + pq,
        "target_margin": W0 + pq
    }

def check_semigroup_example():
    examples = []
    for B, q in [((0, 1, 2), 4), ((0, 1, 3, 4), 4), ((0, 1, 2, 3, 4), 5)]:
        examples.append(check_one_semigroup(B, q))
    # also a residual case with 4<=n<=q and q>=5, n=5=q
    examples.append(check_one_semigroup((0, 1, 2, 3, 5), 5))
    CERT["semigroup_examples"] = examples

def main():
    check_identities_and_n4_formula()
    check_n4_inequality()
    check_q4_n5()
    check_main_ratio()
    check_bruteforce_box()
    check_semigroup_example()
    CERT["all_checks_passed"] = True
    with open("certificate.json", "w") as f:
        json.dump(CERT, f, indent=2, sort_keys=True, default=str)
    print(json.dumps(CERT, indent=2, sort_keys=True, default=str))
    print("ALL SHIFTED-FAMILY RESIDUAL CHECKS PASSED")

if __name__ == "__main__":
    main()

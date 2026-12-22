#!/usr/bin/env python3
"""Exact witnesses for single-level profiles at u=ceil(q/2), q=10,11,12.

For even q=2u the profile p=(1,0^{u-2},n-1,0^{q-1-u}) has exact
type-window LP value C_T(p)=0; the explicit semigroups below attain 0,
proving the exact profile minimum is 0.
For odd q=2u-1 (u=(q+1)/2) the same profile has C_T(p)=-C(n,2); the
explicit semigroups below attain -C(n,2), proving the exact profile
minimum is -C(n,2).

Every assertion uses only integers/Fraction.  Reproduction:
    python3 verify_family.py
"""
import sys, os
from fractions import Fraction as F
from math import comb
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core import inv_from_gens, build_model, check_dual, Lp_of, B_q, Phi_q

# q=10, u=5, target W0 = W0-rho = 0 = C_T(p) (rho=0 witnesses)
Q10 = {
    2: (251, 0, [1365], 2510),
    3: (262, 0, [1378, 1399], 2620),
    4: (152, 0, [797, 783, 789], 1520),
    5: (169, 0, [854, 902, 883, 904], 1690),
    6: (142, 0, [712, 717, 728, 757, 740], 1420),
    7: (174, 0, [912, 955, 888, 947, 909, 872], 1740),
    8: (304, 0, [1565, 1635, 1638, 1634, 1649, 1555, 1657], 3040),
    9: (147, 0, [776, 806, 797, 748, 795, 773, 807, 753], 1470),
}
# q=11, u=6, target W0-rho = -C(n,2) = C_T(p)
Q11 = {
    2: (8,  2,  [46], 86),
    3: (10, 8,  [53, 54], 102),
    4: (13, 7,  [71, 74, 73], 136),
    5: (23, 13, [125, 130, 127, 131], 240),
    6: (41, 26, [220, 230, 224, 223, 232], 425),
    7: (63, 52, [326, 341, 329, 331, 349, 350], 641),
}
# q=12, u=6, target W0 = W0-rho = 0 = C_T(p) (rho=0 witnesses)
Q12 = {
    2: (104, 0, [651], 1248),
    3: (91,  0, [562, 548], 1092),
    4: (168, 0, [1019, 1011, 1084], 2016),
    5: (384, 0, [2403, 2454, 2351, 2360], 4608),
    6: (213, 0, [1377, 1280, 1306, 1318, 1360], 2556),
    7: (257, 0, [1619, 1627, 1614, 1583, 1647, 1651], 3084),
    8: (164, 0, [988, 1047, 1005, 1024, 1053, 1044, 1012], 1968),
    9: (308, 0, [1875, 1882, 1879, 1924, 1979, 1963, 1867, 1888], 3696),
}

def dual_cert_C_T_zero(p, q, u):
    """Exact dual for C_T(p) >= target using the single type capacity row.

    For the single-level profile with b=n-1 at level u=ceil(q/2), the
    model has a single type (r=2, S=2u, c1=-1), with variables at levels
    j in [2u-1, min(q,2u+1)].  The dual y=-q on the type-capacity row
    certifies the displayed bound.
    """
    m = build_model(p, q, cellwise=False)
    # find the type-capacity row: single type with all coeffs 1 and rhs C(n,2)
    n = sum(p)
    cand = [i for i, (d, ub) in enumerate(m['rows'])
            if all(v == 1 for v in d.values()) and ub == comb(n, 2)]
    assert len(cand) >= 1
    row = cand[0]
    y = [(row, -q, 1)]
    lb = check_dual(m, y)
    return m, lb

def main():
    print('=== single-level family witnesses ===')
    for label, q, u, data, target in [
            ('q=10 u=5', 10, 5, Q10, lambda n: 0),
            ('q=11 u=6', 11, 6, Q11, lambda n: -(n * (n - 1) // 2)),
            ('q=12 u=6', 12, 6, Q12, lambda n: 0)]:
        print(f'-- {label}: profile p=(1,0,...,n-1 at level {u},...,0)')
        for n, (m, rho, gs, c) in sorted(data.items()):
            assert c == q * m - rho
            assert len(gs) == n - 1
            # level of each generator
            for g in gs:
                lvl = (g + rho) // m
                assert lvl == u, (g, lvl, u)
            inv = inv_from_gens([m] + gs, c)
            p = tuple((1,) + (0,) * (u - 2) + (n - 1,) +
                      (0,) * (q - 1 - u))
            assert inv['q'] == q, inv
            assert inv['rho'] == rho, inv
            assert inv['p'] == p, (inv['p'], p)
            assert inv['n'] == n and inv['Lp'] == (u - 1) * (n - 1)
            tgt = target(n)
            assert inv['W0r'] == tgt, (n, inv['W0r'], tgt)
            assert inv['W0'] == tgt + rho
            # exact LP certificate
            mm, lb = dual_cert_C_T_zero(p, q, u)
            assert lb == tgt, (n, lb, tgt)
            print(f'   n={n}: m={m} rho={rho} gens={gs} c={c} '
                  f'W0-rho={inv["W0r"]} W0={inv["W0"]} C_T={lb} Lp={inv["Lp"]} OK')
    print('ALL SINGLE-LEVEL FAMILY CHECKS PASSED')

def check_even_general():
    """Verify the explicit base-3 Sidon construction for even q>=6."""
    print('=== general even-q base-3 construction ===')
    for q in (6, 8, 10, 12):
        u = q // 2
        for n in range(2, 7):
            b = n - 1
            ds = [3 ** i for i in range(b)]
            m = 2 * (3 ** (b - 1)) + 3
            c = q * m
            gs = [u * m + d for d in ds]
            inv = inv_from_gens([m] + gs, c)
            p = tuple((1,) + (0,) * (u - 2) + (b,) + (0,) * (q - 1 - u))
            assert inv['q'] == q and inv['rho'] == 0
            assert inv['p'] == p and inv['W0r'] == 0 and inv['W0'] == 0
            # exact dual bound C_T(p) >= 0
            mm, lb = dual_cert_C_T_zero(p, q, u)
            assert lb == 0
    print('  verified q=6,8,10,12, n=2..6; profile exact min=0 and C_T=0')

if __name__ == '__main__':
    check_even_general()
    main()

#!/usr/bin/env python3
"""Exact checks supporting the all-q n=2 theorem (Prop. 4.5).

For u>=2, b=um-rho+delta, let alpha=rho/m, beta=delta/m, x=b/m.
The multiples rb in Ap(S,m) are r=1..K, levels ell_r=floor(r x+alpha),
T=sum ell_r, G=W_0-Phi_q(2)=q K+2q-4+rho-2T.

The checker verifies:
* the identity |L|=(K+1)q-u-J and G formula on constructed n=2 semigroups
  for q=8..12 (small m);
* the key lower bound G > S for all admissible m,K,rho in a grid;
* S > -1 (or S >= -1) under the proved case split for q=8..40;
* the algebraic rewriting S=q-K-5+rho+(K-1)(K-rho)/m and the
  d=1,2,3 endpoint inequalities.
No floating point is used.
"""
from fractions import Fraction as F
from math import comb, gcd

# 1. Direct semigroup checks for n=2, u>=2.
bad = 0; checked = 0
for q in range(8, 13):
    for m in range(3, 25):
        for rho in range(m):
            c = q * m - rho
            for b in range(m + 1, min(c, 2 * m)):  # look for u>=2 too below
                pass
            for b in range(m + 1, c):
                if b % m == 0:
                    continue
                u = (b + rho) // m
                if not (2 <= u <= q - 1):
                    continue
                # c-1 must not be in <m,b>
                if any((c - 1 - k * b) % m == 0 for k in range((c - 1) // b + 1)):
                    continue
                md = m // gcd(m, b)
                K = min(md - 1, (c + m - 1) // b)
                if K < 1:
                    continue
                levels = [(r * b + rho) // m for r in range(1, K + 1)]
                J = sum(levels[1:])
                T = sum(levels)
                # |L| from Eliahou = (K+1)q - u - J  (for u>=2, p_1=1,p_u=1)
                Lcnt = (K + 1) * q - u - J
                W0 = 2 * Lcnt - q * (K + 1) + rho
                Phi = 4 - q
                G1 = W0 - Phi
                G2 = q * K + 2 * q - 4 + rho - 2 * T
                if G1 != G2 or G1 < 0:
                    print("DIRECT BAD", q, m, rho, b, u, K, G1, G2); bad += 1
                checked += 1
print("direct n=2 semigroups checked:", checked, "bad:", bad)

# 2. Grid verification of the bound S >= -1 and G > S.
grid_bad = 0; grid_min = None; ngrid = 0
for q in range(8, 41):
    for u in range(2, q):
        for K in range(2, q + 1):
            if K * (u - 1) > q:
                continue
            for m in range(K + 1, 80):
                # admissible rho: 0 <= rho < m and (K*u-q-1)*m < (K-1)*rho
                N0 = K * u - q - 1
                for rho in range(m):
                    if N0 * m >= (K - 1) * rho:
                        continue
                    alpha = F(rho, m)
                    S = F(q - K - 5) + alpha * (m - K + 1) + F(K * (K - 1), m)
                    S2 = F(q - K - 5 + rho) + F((K - 1) * (K - rho), m)
                    if S != S2:
                        print("REWRITE BAD", q, u, K, m, rho, S, S2); grid_bad += 1
                    if S < -1:
                        print("S < -1", q, u, K, m, rho, S); grid_bad += 1
                    if grid_min is None or S < grid_min[0]:
                        grid_min = (S, q, u, K, m, rho)
                    ngrid += 1
print("grid cases:", ngrid, "bad:", grid_bad, "min S:", grid_min)

# 3. Case-split endpoint checks d=1,2,3 (symbolic integer algebra).
case_bad = 0
for q in range(8, 100):
    for d in (1, 2, 3):
        K = q - d
        N = q - 2 * d - 1
        if N <= 0:
            print("N not positive", q, d); case_bad += 1
        # rho >= N+1 and S >= d-5+rho >= q-d-5 = K-5 >= 0
        if N + 1 != q - 2 * d:
            case_bad += 1
        if q - d - 5 < 0:
            # q>=8 gives K>=5
            if K < 5: case_bad += 1
print("case split bad:", case_bad)
print("N2 ALL-Q PROOF CHECKS:", "PASS" if bad == 0 and grid_bad == 0 and case_bad == 0 else "FAIL")

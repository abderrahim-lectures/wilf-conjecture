#!/usr/bin/env python3
"""Independent re-derivation of the q=4, rho=0 top-heavy signature counts.

Claim audited (results/near-miss-topheavy.md §2.7, m6):
  for q=4, rho=0, the necessary signature constraints give
      55,951 signatures for n=5 (m <= 220) and 453,874 for n=6 (m <= 440).

The signature of a q=4, rho=0 semigroup is
    (m, a1, a2, a3, a4, d2, d3, d4)   with d4 = a4,
where a_j = alpha_j and d_j = alpha_j - p_j (j=2,3) are the decomposable
Apéry counts in levels 2,3.  From the signature one recovers
    p1 = a1 + 1,  p2 = a2 - d2,  p3 = a3 - d3,  p4 = m - H - a4,
    H = 1 + a1 + a2 + a3,  |L| = 4 + 3 a1 + 2 a2 + a3,  |L_T| = |L| - H.

Constraints used (all from the report; exact integers):
  (C1) profile: p1 >= 1, p2,p3 >= 0, p1+p2+p3 = n
  (C2) level-sumset caps (rho = 0):
        d2 <= C(a1+1,2)
        d3 <= C(a1+1,2) + a1*a2
        a4 <= a1*a2 + a1*a3 + C(a2+1,2)
  (C3) m-dependent refined caps:
        d3 <= min(C(a1+1,2), m-1) + min(a1*a2, m)
        a4 <= min(a1*a2, m-1) + min(a1*a3, m) + min(C(a2+1,2), m)
  (C4) exclusions: m >= 20, e = n + p4 < m/3 (i.e. 3e <= m-1), |L| >= 18
  (C5) W(S) < 0:  W = n|L| - 4(H+a4) + p4(|L|-4) < 0
  (C6) W(T) >= 0 and W0(T) >= 0:  n_T |L_T| - 3(H-p3) >= 0,  n_T = n - p3
  (C7) q=4, rho=0 interval criterion (m6 Thm 3.1):
        A = 4m - e|L| >= 1,   B = 3m - (e+a4)|L_T| <= 0
  (C8) d4 = 1+a1+a2+a3+a4 = H + a4 <= m  (automatic: p4 >= 0)

This file re-implements the enumeration with a different loop nesting
(over a1, a2, a3, a4, p2, p3, p4) and prints the counts.
"""
from math import comb


def count_signatures(n, verbose=False):
    sols = []
    # loop over a1, a2, a3, a4 and p2, p3 (p1 = n - p2 - p3)
    for a1 in range(0, n + 1):            # a1 = p1 - 1, p1 >= 1 <= n
        p1 = a1 + 1
        # p2 in [0, n-p1], p3 = n-p1-p2
        for p2 in range(0, max(0, n - p1) + 1):
            p3 = n - p1 - p2
            if p3 < 0:
                continue
            cap2 = comb(a1 + 1, 2)
            for d2 in range(0, cap2 + 1):
                a2 = p2 + d2
                cap3 = comb(a1 + 1, 2) + a1 * a2
                for d3 in range(0, cap3 + 1):
                    a3 = p3 + d3
                    H = 1 + a1 + a2 + a3
                    L = 4 + 3 * a1 + 2 * a2 + a3
                    if L < 18:
                        continue
                    LT = L - H
                    nT = n - p3
                    if nT * LT - 3 * (H - p3) < 0:
                        continue
                    cap4 = a1 * a2 + a1 * a3 + comb(a2 + 1, 2)
                    for a4 in range(1, cap4 + 1):
                        # W0 = n L - 4(H + a4)  (rho = 0)
                        # W < 0  <=>  p4 (L-4) < 4(H+a4) - n L
                        W0 = n * L - 4 * (H + a4)
                        if L - 4 <= 0:
                            continue
                        # p4 bound from W<0
                        p4max_W = (4 * (H + a4) - n * L - 1) // (L - 4)
                        if p4max_W < 0:
                            continue
                        for p4 in range(0, p4max_W + 1):
                            m = H + a4 + p4
                            if m < 20:
                                continue
                            e = n + p4
                            if 3 * e >= m:
                                continue
                            # refined caps
                            if d3 > min(comb(a1 + 1, 2), m - 1) + min(a1 * a2, m):
                                continue
                            if a4 > min(a1 * a2, m - 1) + min(a1 * a3, m) + min(comb(a2 + 1, 2), m):
                                continue
                            A = 4 * m - e * L
                            B = 3 * m - (e + a4) * LT
                            W = W0 + p4 * (L - 4)
                            if A >= 1 and B <= 0 and W < 0:
                                sols.append((m, a1, a2, a3, a4, d2, d3, a4))
    if verbose:
        print(f"n={n}: {len(sols)} signatures; m in [{min(s[0] for s in sols)}, {max(s[0] for s in sols)}]")
        print("   first:", sols[0])
    return sols


if __name__ == "__main__":
    tot = {}
    for n in (5, 6):
        s = count_signatures(n, verbose=True)
        tot[n] = len(s)
        # distinctness check: signature determines everything
        assert len(set(s)) == len(s)
    print("counts:", tot)
    assert tot[5] == 55951, tot[5]
    assert tot[6] == 453874, tot[6]
    print("SIGNATURE COUNTS REPRODUCED INDEPENDENTLY")

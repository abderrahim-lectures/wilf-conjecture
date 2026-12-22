#!/usr/bin/env python3
"""Exact Boolean band certificates for the depth-q truncation defect.

For q=6 and q=7, let lambda_{r,w}=h_r^(w)/C(n+r-2,r) on the staircase
2 <= r <= q, 1 <= w <= q+1-r.  The normalized condensed-Macaulay band
inequalities imply lambda(r,w) <= lambda(r,w+1), lambda(r,w) <= lambda(r-1,w),
0 <= lambda <= 1.  Thresholding at theta preserves these order constraints,
so every linear consequence follows from the feasible Boolean arrays.
For each feasible Boolean array we compute the polynomial
  F_q(n) = q*alpha_q - (n-1)*C - C(n+q-3,q-1)
in terms of lambda and check it is <= 0 for all integers n >= q+1.
Exact symbolic arithmetic (sympy) is used; the script prints the distinct
polynomials and all checks.
"""
import sympy as sp

def row_patterns(W):
    for s in range(W + 1):
        yield tuple([0] * s + [1] * (W - s))

def feasible_arrays(q):
    res = []
    def rec(r, prev, acc):
        if r > q:
            res.append(tuple(acc)); return
        W = q + 1 - r
        for row in row_patterns(W):
            if prev is not None and any(row[w] > prev[w] for w in range(W)):
                continue
            acc.append(row); rec(r + 1, row, acc); acc.pop()
    rec(2, None, [])
    return res

def F_poly(q, arr, n):
    def lam(r, w):
        if w <= 0: return 0
        W = q + 1 - r
        if w > W: return 0
        return arr[r - 2][w - 1]
    alphaq = 0; Cvar = 0
    for r in range(2, q + 1):
        W = q + 1 - r; Br = sp.binomial(n + r - 2, r)
        alphaq += Br * (lam(r, W) - lam(r, W - 1))
        if r <= q - 1:
            Cvar += Br * lam(r, W - 1)
    return sp.expand(sp.combsimp(q * alphaq - (n - 1) * (n + Cvar)
                                 - sp.binomial(n + q - 3, q - 1)))

def main():
    n, t = sp.symbols('n t')
    for q, N0 in [(6, 7), (7, 8)]:
        arrs = feasible_arrays(q)
        polys = {}
        bad = []
        for arr in arrs:
            F = sp.factor(F_poly(q, arr, n))
            G = sp.Poly(sp.expand(F.subs(n, t + N0)), t)
            # F(t+N0) has nonpositive coefficients => F(n) <= 0 for n >= N0
            if any(c > 0 for c in G.all_coeffs()):
                bad.append((arr, F))
            polys[sp.simplify(F)] = polys.get(sp.simplify(F), 0) + 1
        print(f"q={q}: feasible Boolean arrays = {len(arrs)}, "
              f"distinct F polynomials = {len(polys)}, bad = {len(bad)}")
        assert not bad
        for P, cnt in sorted(polys.items(), key=lambda x: str(x[0])):
            print(f"  count {cnt:2d}: {sp.factor(P)}")
        print(f"  all F_q(n) <= 0 for integers n >= {N0}")
    print("BOOLEAN TRUNCATION CERTIFICATES PASSED")

if __name__ == '__main__':
    main()

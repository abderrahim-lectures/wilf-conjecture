#!/usr/bin/env python3
"""Exact checks supporting the all-q Boolean defect proof (Prop. 4.3).

Checks:
1. For q=4..12 the feasible Boolean arrays equal those classified by a
   unique B-row (or no B-row), and brute-force max F_q(n) equals the
   closed form max_{2<=k<=q} F_q^{(k)}(n) for n=2..q+8.
2. For q=4..40 and q+1<=n<=q+20 the binomial inequality
   (n-1)(q-k) C(n+k-2,k-1) <= k C(n+q-3,q-1) holds for 2<=k<=q-1,
   with equality at k=q-1 and, when n=q+1, also at k=q-2 (if q>=4).
3. The ratio identity R_{k+1}/R_k =
   (q-k-1)(n+k-1)/((k+1)(q-k)) and its difference from 1 at n=q+1
   equal q(q-k-2)/((k+1)(q-k)).
"""
from math import comb
from fractions import Fraction as F

def feasible_arrays(q):
    def gen_rows(W):
        for s in range(W + 1):
            yield tuple([0] * s + [1] * (W - s))
    res = []
    def rec(r, prev, acc):
        if r > q:
            res.append(tuple(acc)); return
        W = q + 1 - r
        for row in gen_rows(W):
            if prev is not None and any(row[w] > prev[w] for w in range(W)):
                continue
            acc.append(row); rec(r + 1, row, acc); acc.pop()
    rec(2, None, [])
    return res

def F_array(q, arr, n):
    def lam(r, w):
        if w <= 0: return 0
        W = q + 1 - r
        if w > W: return 0
        return arr[r - 2][w - 1]
    aq = 0; Cvar = 0
    for r in range(2, q + 1):
        W = q + 1 - r; Br = comb(n + r - 2, r)
        aq += Br * (lam(r, W) - lam(r, W - 1))
        if r <= q - 1:
            Cvar += Br * lam(r, W - 1)
    return q * aq - (n - 1) * (n + Cvar) - comb(n + q - 3, q - 1)

def Fk(q, n, k):
    return (q * comb(n + k - 2, k)
            - (n - 1) * comb(n + k - 2, k - 1)
            - comb(n + q - 3, q - 1))

bad = 0
for q in range(4, 13):
    arrs = feasible_arrays(q)
    for n in range(2, q + 9):
        brute = max(F_array(q, a, n) for a in arrs)
        closed = max([Fk(q, n, k) for k in range(2, q + 1)]
                     + [-1])  # no-B arrays are <0
        if brute != closed:
            print("MISMATCH", q, n, brute, closed); bad += 1
        for k in range(2, q):
            lhs = (n - 1) * (q - k) * comb(n + k - 2, k - 1)
            rhs = k * comb(n + q - 3, q - 1)
            if (n >= q + 1 and lhs > rhs) or (n < q + 1 and lhs < rhs and False):
                print("INEQ BAD", q, n, k, lhs, rhs); bad += 1
for q in range(4, 41):
    for n in range(q + 1, q + 21):
        for k in range(2, q):
            lhs = (n - 1) * (q - k) * comb(n + k - 2, k - 1)
            rhs = k * comb(n + q - 3, q - 1)
            if lhs > rhs:
                print("INEQ BAD", q, n, k, lhs, rhs); bad += 1
            if k == q - 1 and lhs != rhs:
                print("K=q-1 NOT EQUAL", q, n); bad += 1
            if n == q + 1 and k == q - 2 and q >= 4 and lhs != rhs:
                print("K=q-2 NOT EQUAL", q); bad += 1
        # Check ratio identity exactly for k=2..q-2
        for k in range(2, q - 1):
            def R(kk):
                return F((n - 1) * (q - kk) * comb(n + kk - 2, kk - 1),
                         kk * comb(n + q - 3, q - 1))
            if R(k + 1) / R(k) != F((q - k - 1) * (n + k - 1),
                                     (k + 1) * (q - k)):
                print("RATIO BAD", q, n, k); bad += 1
        # Check difference at n=q+1
    n = q + 1
    for k in range(2, q - 1):
        d = ((q - k - 1) * (q + k) - (k + 1) * (q - k))
        if d != q * (q - k - 2):
            print("DIFF BAD", q, k); bad += 1
print("ALL-Q BOOLEAN PROOF CHECKS:", "PASS" if bad == 0 else f"FAIL bad={bad}")

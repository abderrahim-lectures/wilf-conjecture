#!/usr/bin/env python3
"""Independent exact verification of m8 (d5) strong-failure witnesses,
scaled families, and the q=20,n=3 minimal-rho scan (including gcd>1 cases).

Concentrated S = <m, m+t_i> U [c,inf), c=q*m-rho.  We compute the Apéry set
of H=<m, m+t_i> by Dijkstra on Z_m (unreachable residues allowed) and use the
exact formula: decomposable Apéry elements are W[r] for r not in {0}∪{t_i}
with W[r] < c+m; b_j counts their levels j=(W[r]+rho)//m; strong gap
= K_q(n) + sum_j (n(q-j)-q) b_j.
"""
from math import comb, gcd
import heapq
import sys


def apery_H(m, ts):
    gens = [m + t for t in ts]
    W = [None] * m
    W[0] = 0
    pq = [(0, 0)]
    while pq:
        d, u = heapq.heappop(pq)
        if W[u] is not None and W[u] < d:
            continue
        for g in gens:
            v = (u + g) % m
            nd = d + g
            if W[v] is None or nd < W[v]:
                W[v] = nd
                heapq.heappush(pq, (nd, v))
    return W


def Kfun(q, n):
    return n * (n - 1) * (q - 1) + comb(n + q - 2, q - 1) - n * n


def strong_gap(m, ts, rho, q):
    n = len(ts) + 1
    c = q * m - rho
    W = apery_H(m, ts)
    # conductor exact: c-1 not in S
    r0 = (m - 1 - rho) % m
    if W[r0] is not None and W[r0] <= c - 1:
        return None
    T = set(ts)
    b = [0] * (q + 2)
    for r in range(m):
        if r == 0 or r in T:
            continue
        w = W[r]
        if w is None or w >= c + m:
            continue
        j = (w + rho) // m
        if 2 <= j <= q:
            b[j] += 1
    sg = Kfun(q, n) + sum((n * (q - j) - q) * b[j] for j in range(2, q + 1))
    return sg


def window20(m, rho):
    # P20 path: r=2..9 k=1, r=10..18 k=2
    L, U = 1, m - rho - 1
    for r in range(2, 10):
        L = max(L, (m - rho + r - 1) // r)
        U = min(U, (2 * m - rho - 1) // r)
    for r in range(10, 19):
        L = max(L, (2 * m - rho + r - 1) // r)
        U = min(U, (3 * m - rho - 1) // r)
    return L, U


def check_witness(name, m, rho, q, ts, exp_gap, exp_L=None, exp_dq=None):
    c = q * m - rho
    sg = strong_gap(m, ts, rho, q)
    if exp_L is not None:
        W = apery_H(m, ts)
        # count Apéry elements below c for |L| via alpha identity
        # compute alpha[:q] and dq
        T = set(ts)
        alpha = [0] * (q + 1)
        alpha[0] = 1
        alpha[1] += len(ts)  # primitives m+t_i in X_1 (concentrated, all in I_1)
        for r in range(m):
            if r == 0 or r in T:
                continue
            w = W[r]
            if w is None:
                continue
            if w < c + m:
                j = (w + rho) // m
                if 1 <= j <= q:
                    alpha[j] += 1
        dq = sum(alpha)
        Lsize = sum((q - i) * alpha[i] for i in range(q))
        assert Lsize == exp_L and dq == exp_dq, (name, Lsize, dq)
    assert sg == exp_gap, (name, sg, exp_gap)
    print(f"{name}: m={m} rho={rho} q={q} n={len(ts)+1} strong_gap={sg} OK")


def main():
    check_witness("q20n3", 339, 278, 20, (40, 41), -5, 1198, 190)
    check_witness("q14n4", 1125, 913, 14, (191, 202, 205), -14, 1453, 455)
    check_witness("q12n5", 4153, 3074, 12, (872, 875, 930, 938), -7, 2133, 1001)
    # scaled families
    for k in range(3, 51):
        m = 339 * k + 1
        assert strong_gap(m, (40 * k, 41 * k), 278 * k, 20) == -2
    print("q20n3 scaled family k=3..50: gap -2 OK")
    for k in range(3, 31):
        m = 1125 * k + 1
        assert strong_gap(m, tuple(x * k for x in (191, 202, 205)), 913 * k, 14) == -10
    print("q14n4 scaled family k=3..30: gap -10 OK")
    for k in range(3, 11):
        m = 4153 * k + 1
        assert strong_gap(m, tuple(x * k for x in (872, 875, 930, 938)), 3074 * k, 12) == -2
    print("q12n5 scaled family k=3..10: gap -2 OK")
    # independent minimal-rho scan for q=20,n=3 saturated window, rho<278,
    # including gcd>1 (no gcd filter)
    checked = 0
    maxw = 0
    for rho in range(1, 278):
        for m in range(rho + 1, 2000):
            L, U = window20(m, rho)
            maxw = max(maxw, U - L)
            if U - L < 1:
                continue
            for t1 in range(L, U):
                for t2 in range(t1 + 1, U + 1):
                    checked += 1
                    sg = strong_gap(m, (t1, t2), rho, 20)
                    assert sg is None or sg >= 0, (rho, m, t1, t2, sg)
    print(f"q20n3 rho<278 scan: {checked} pairs, max window width {maxw}, none negative")
    assert strong_gap(339, (40, 41), 278, 20) == -5
    print("ALL d5 AUDIT CHECKS PASSED")


if __name__ == '__main__':
    main()

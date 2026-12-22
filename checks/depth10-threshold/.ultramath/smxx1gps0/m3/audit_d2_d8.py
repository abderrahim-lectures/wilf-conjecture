#!/usr/bin/env python3
"""Independent exact audit of d2/m5 Family A/B_k values and d8/m4 n=2 theorem."""
import sys, os
from math import comb
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core import inv_from_gens, Phi_q, B_q, Lp_of

def single_level_fast(q, u, m, a, deltas):
    """Exact single-level evaluator without O(m) Apéry array.

    B_i = u*m - rho + delta_i = (u-1)*m + a + delta_i, rho=m-a,
    c=q*m-rho.  Returns dict with profile, b_j, W0-rho, W0 if valid.
    """
    b = len(deltas); rho = m - a; c = q * m - rho
    B = [(u - 1) * m + a + d for d in deltas]
    if len(set(B)) != b or any(not (0 < x < c) for x in B):
        return None
    # multiset sums of sizes 0..q-1, minimal size per sum
    best = {}
    def rec(i, left, s, sz):
        if left == 0:
            if s not in best or sz < best[s]:
                best[s] = sz
            return
        if i == b:
            return
        for k in range(left + 1):
            rec(i + 1, left - k, s + k * B[i], sz + k)
    for r in range(q):
        rec(0, r, 0, 0)
    # candidate sums with level in [1,q]
    cand = []
    for x, sz in best.items():
        if x == 0:
            continue
        j = (x + rho) // m
        if 1 <= j <= q:
            cand.append((x, sz, j))
    # conductor check: c-1 not in S below c (multiples m only residue 0)
    rc = (c - 1) % m
    if rc == 0:
        return None
    for x in best:
        if x <= c - 1 and x % m == rc:
            return None
    # minimal candidate per residue; Apéry also checks fill >= c
    minres = {}
    for x, sz, j in cand:
        r = x % m
        if r == 0:
            return None
        if r not in minres or x < minres[r]:
            minres[r] = x
    Ap = set()
    for x, sz, j in cand:
        r = x % m
        w = minres[r]
        fill = c + ((r - c) % m)
        if fill < w:
            w = fill
        if x == w:
            Ap.add(x)
    # primitives in L: B elements (size1) that are Apéry, plus m at level 1
    pj = [0] * (q - 1)
    pj[0] = 1
    for x, sz, j in cand:
        if sz == 1 and x in Ap and x < c:
            pj[j - 1] += 1
    expected = tuple((1,) + (0,) * (u - 2) + (b,) + (0,) * (q - 1 - u))
    if tuple(pj) != expected:
        return None
    n = 1 + b
    if n != sum(expected):
        return None
    Lp = Lp_of(expected)
    bj = {}
    for x, sz, j in cand:
        if x in Ap and sz >= 2:
            bj[j] = bj.get(j, 0) + 1
    W0r = n * (n - 1) * (q - 1) - n * Lp
    for j, cnt in bj.items():
        W0r += (n * (q - j) - q) * cnt
    return dict(profile=expected, n=n, Lp=Lp, bj=bj, W0r=W0r, W0=W0r + rho,
                rho=rho, c=c)

def famA_params(q, n):
    # d5/d6-style / d2 fast_check_familyA parameters
    b = n - 1; Base = 3 * q + 1
    deltas = [Base ** i for i in range(b)]
    M = 2 * (q - 1) - 2 + (q - 1) * deltas[-1]
    m = M + q + 10
    rho = m - 2
    return q, 2, m, 2, deltas   # a = m - rho = 2

def famB_params(q, n, k):
    b = n - 1; K = 2 * q + 1; Base = q + 1
    es = [K * (Base ** i) for i in range(b)]
    Emax = q * es[-1]
    need = 2 * q + Emax
    m = k * (need + 1)
    while m // k <= need:
        m += k
    rho = m - 2
    a = 2
    deltas = [m // k + e for e in es]
    return q, 2, m, a, deltas

def main():
    print('=== Family A audit ===')
    fa = {}
    for q, n, expect in [(10, 3, -52), (10, 4, -216), (11, 4, -282),
                         (11, 5, -996), (12, 5, -1360)]:
        qq, u, m, a, ds = famA_params(q, n)
        r = single_level_fast(qq, u, m, a, ds)
        assert r is not None and r['W0r'] == expect, (q, n, r, expect)
        fa[(q, n)] = r
        print(f'  q={q} n={n}: m={m} W0-rho={r["W0r"]} OK')
    print('=== Family B_k audit (k=floor(q/2)) ===')
    fb = {}
    cases = [(11, 4, 5, -296), (11, 5, 5, -1075), (11, 6, 5, -3242),
             (12, 5, 6, -1367), (12, 6, 6, -4488),
             (13, 3, 6, -90), (13, 4, 6, -500)]
    for q, n, k, expect in cases:
        qq, u, m, a, ds = famB_params(q, n, k)
        r = single_level_fast(qq, u, m, a, ds)
        assert r is not None and r['W0r'] == expect, (q, n, k, r, expect)
        fb[(q, n, k)] = r
        print(f'  q={q} n={n} k={k}: m={m} W0-rho={r["W0r"]} '
              f'(Phi-n(n-1)={Phi_q(n,q)-n*(n-1)}) OK')
    print('=== d8 n=2 equality families S_q,T_q ===')
    for q in (10, 11, 12, 13):
        # S_q = <2q-3, 2q-1> U [2q^2-5q+5, inf)
        m1 = 2 * q - 3; g1 = 2 * q - 1; c1 = 2 * q * q - 5 * q + 5
        inv1 = inv_from_gens([m1, g1], c1)
        assert inv1['q'] == q and inv1['n'] == 2 and inv1['W0r'] == 2 - q
        # T_q = <2q-5, 2q-3> U [2q^2-7q+9, inf)  (concentrated profile (2,0...))
        m2 = 2 * q - 5; g2 = 2 * q - 3; c2 = 2 * q * q - 7 * q + 9
        inv2 = inv_from_gens([m2, g2], c2)
        assert inv2['q'] == q and inv2['n'] == 2 and inv2['W0r'] == 4 - q
        print(f'  q={q}: S_q m={m1} c={c1} W0-rho={inv1["W0r"]} '
              f'profile={inv1["p"]}; T_q m={m2} c={c2} '
              f'W0-rho={inv2["W0r"]} profile={inv2["p"]} OK')
    print('ALL d2/d8 AUDIT CHECKS PASSED')

if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Exact checks for the analytic results of results/closest-key-lemmas.md.

All arithmetic is exact integer arithmetic (Python ints).  No floating point.
Checks:
  1. B_q(n) = min_k (q-k)(n^2 - C(n+k-1,k)) and the criterion
     B_q(n) = Phi_q(n) <=> (q<=6 or n=1 or n>=q) for q=4..30, n=1..40.
  2. General-profile band inequality
        W_0(S) - rho(S) + n L_p(S) >= B_q(n)
     on all numerical semigroups of multiplicity m=3..7 (Kunz enumeration).
  3. Equality in the concentrated band bound: the minimizing suffix arrays
     and the level restriction; nonattainment for q>=7, 2<=n<=q-1.
  4. Shifted family attains W_0-rho=Phi_q(n) for q=4..8, n=2..5.
  5. Bacher counterexamples (18,10),(78,5), strong witness (20,3), and the
     general-profile example <5,7> U [17,inf).
  6. Completion identities on all enumerated semigroups.
"""
from math import comb

def gen_kunz(m, qmax):
    x = [0] * m; out = []
    def rec(i):
        if i == m:
            out.append(tuple(x)); return
        for v in range(1, qmax + 1):
            x[i] = v; ok = True
            for a in range(1, i // 2 + 1):
                if x[a] + x[i - a] < v:
                    ok = False; break
            if ok:
                for a in range(1, i + 1):
                    if a + i >= m and x[a] + x[i] + 1 < x[a + i - m]:
                        ok = False; break
            if ok: rec(i + 1)
        x[i] = 0
    rec(1)
    return out

def counts_from_members(inS, m, c, q, rho):
    lim = len(inS)
    pos = [s for s in range(m, lim) if inS[s]]
    P = []; Dq = 0
    lo, hi = q * m - rho, (q + 1) * m - rho
    for s in pos:
        dec = False
        for a in pos:
            if a > s // 2: break
            if inS[s - a]:
                dec = True; break
        if dec:
            if lo <= s < hi: Dq += 1
        else:
            P.append(s)
    X = [s for s in range(lim) if inS[s] and (s == 0 or not (s >= m and inS[s - m]))]
    Pset = set(P)
    return P, Dq, X, Pset

def invariants(x, m):
    w = [0] + [i + m * x[i] for i in range(1, m)]
    c = max(w) - m + 1
    q = -(-c // m); rho = q * m - c
    lim = c + m
    inS = bytearray(lim)
    for s in range(lim):
        inS[s] = 1 if s >= w[s % m] else 0
    P, Dq, X, Pset = counts_from_members(inS, m, c, q, rho)
    Lcnt = sum(inS[:c])
    n = sum(1 for p in P if p < c)
    W0 = n * Lcnt - q * Dq + rho
    pq = sum(1 for p in P if q * m - rho <= p < (q + 1) * m - rho)
    W = len(P) * Lcnt - c
    lvl = lambda s: (s + rho) // m
    pj = [0] * (q + 1)
    for p in P:
        if p < c: pj[lvl(p)] += 1
    Lp = sum((j - 1) * pj[j] for j in range(1, q))
    return dict(m=m, c=c, q=q, rho=rho, n=n, W0=W0, L=Lcnt, pq=pq, W=W,
                pj=pj, Lp=Lp, P=P)

def Phi(q, n): return n * n - comb(n + q - 2, q - 1)
def Bfun(q, n): return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))
def Bterm(q, n, k): return (q - k) * (n * n - comb(n + k - 1, k))

def check_criterion():
    for q in range(4, 31):
        for n in range(1, 41):
            B = Bfun(q, n); P = Phi(q, n)
            expect = (q <= 6 or n == 1 or n >= q)
            assert (B == P) == expect, (q, n, B, P, expect)
    print("criterion OK: B_q(n)=Phi_q(n) iff q<=6 or n=1 or n>=q (q<=30,n<=40)")

def check_band_enum():
    total = 0; equal = 0; min_slack = None; arg = None
    for m in range(3, 8):
        for x in gen_kunz(m, m):
            z = invariants(x, m); q = z['q']
            if q < 4: continue
            total += 1
            n = z['n']; B = Bfun(q, n)
            slack = z['W0'] - z['rho'] + n * z['Lp'] - B
            assert slack >= 0, (m, x, z, B)
            assert z['W0'] >= n * n - comb(n + q - 1, q - 1), (m, x, z, 'C_q')
            R = min((q - k) * (n - comb(n + k - 1, k)) for k in range(3, q + 1))
            assert z['W0'] - z['rho'] >= R, (m, x, z, 'R_q')
            if slack == 0: equal += 1
            if min_slack is None or slack < min_slack:
                min_slack = slack; arg = (m, x, z['q'], z['rho'], n, z['pj'][:q], z['W0'], z['Lp'], B)
            # completion identities and W>=0
            c = z['c']; L = z['L']; pq = z['pq']; W0 = z['W0']
            assert W0 == n * L - c + q * pq
            assert z['W'] == W0 + pq * (L - q)
            assert q * z['W'] == L * W0 - (L - q) * (n * L - c)
            assert z['W'] >= 0, (m, x, z, 'Wilf failure')
            if n * L < c:
                assert L * W0 >= (L - q) * (n * L - c)
    print("enumerated semigroups m=3..7:", total, "band inequality OK; equalities", equal,
          "min slack", min_slack, "at", arg)

def check_binomial_lemma():
    def Cq(q, n): return n * n - comb(n + q - 1, q - 1)
    for q in range(5, 81):
        for n in range(1, 81):
            for k in range(1, q + 1):
                lhs = (q - k) * (n * n - comb(n + k - 1, k)) - n * (q - 3) * (n - 1)
                assert lhs >= Cq(q, n), (q, n, k, lhs, Cq(q, n))
    print("binomial lemma (1.8c) OK for 5<=q<=80, 1<=n<=80, 1<=k<=q")

def check_suffix_nonattainment():
    for q in range(7, 25):
        for n in range(2, q):
            vals = [Bterm(q, n, k) for k in range(1, q + 1)]
            mn = min(vals)
            ks = [k + 1 for k, v in enumerate(vals) if v == mn]
            assert all(k <= q - 2 for k in ks), (q, n, ks)
            assert mn < Phi(q, n)  # strict: k=q-1 is not minimizing
    print("suffix minimizers: for q>=7, 2<=n<=q-1 all minimizing k <= q-2 (q<=24)")

def shifted_family(q, Bset):
    D = max(Bset); K = max((q - 2) * D, D + 1) + 1
    # choose m>(q-1)(K+D), rho=m-2K in [0,m-1]
    m = (q - 1) * (K + D) + 1
    rho = m - 2 * K
    assert 0 <= rho < m
    c = (q - 1) * m + 2 * K
    a = m + K
    gens = [m] + [a + b for b in Bset]
    # build S=<gens> U [c,inf)
    lim = c + m
    reach = [False] * lim; reach[0] = True
    for v in range(lim):
        if reach[v]:
            for g in gens:
                if v + g < lim: reach[v + g] = True
    inS = bytearray(lim)
    for s in range(c, lim): inS[s] = 1
    for s in range(c):
        if reach[s]: inS[s] = 1
    assert not inS[c - 1]
    # actual conductor may be lower? verify exactly c
    P, Dq, X, Pset = counts_from_members(inS, m, c, q, rho)
    Lcnt = sum(inS[:c]); n = sum(1 for p in P if p < c)
    W0 = n * Lcnt - q * Dq + rho
    assert n == len(Bset) + 1 and W0 - rho == Phi(q, n), (q, Bset, n, W0 - rho, Phi(q, n))
    return q, n, W0 - rho

def check_shifted():
    import itertools
    cnt = 0
    for q in range(4, 9):
        for n in range(2, 6):
            if n == 2: Bset = [0]
            else: Bset = [0] + [q ** i for i in range(n - 2)]
            # check B_h multiset distinctness up to q-1
            from itertools import combinations_with_replacement
            for r in range(1, q):
                sums = [sum(c) for c in combinations_with_replacement(Bset, r)]
                assert len(sums) == len(set(sums)), (q, Bset, r)
            shifted_family(q, Bset); cnt += 1
    print("shifted family equality OK for", cnt, "(q,n) pairs")

def check_witnesses():
    # Bacher q=18,n=10 and q=78,n=5 reported exact invariants
    for (q, n, W0) in [(18, 10, -3142150), (78, 5, -1667445)]:
        assert W0 >= Bfun(q, n)
        assert W0 < Phi(q, n)
    # strong witness (20,3): S=<339,379,380> U [6502,inf)
    m = 339; gens = [339, 379, 380]; c = 6502
    lim = c + m
    reach = [False] * lim; reach[0] = True
    for v in range(lim):
        if reach[v]:
            for g in gens:
                if v + g < lim: reach[v + g] = True
    inS = bytearray(lim)
    for s in range(c, lim): inS[s] = 1
    for s in range(c):
        if reach[s]: inS[s] = 1
    assert not inS[c - 1]
    q = -(-c // m); rho = q * m - c
    P, Dq, X, Pset = counts_from_members(inS, m, c, q, rho)
    Lcnt = sum(inS[:c]); n = sum(1 for p in P if p < c)
    W0 = n * Lcnt - q * Dq + rho
    assert (q, rho, n, Lcnt, Dq, W0) == (20, 278, 3, 1198, 190, 72), (q, rho, n, Lcnt, Dq, W0)
    assert W0 - rho == -206 < Phi(20, 3) == -201
    # general-profile example <5,7> U [17,inf): q=4,n=2,rho=3,W0=1,Lp=1
    m = 5; gens = [5, 7]; c = 17
    lim = c + m
    reach = [False] * lim; reach[0] = True
    for v in range(lim):
        if reach[v]:
            for g in gens:
                if v + g < lim: reach[v + g] = True
    inS = bytearray(lim)
    for s in range(c, lim): inS[s] = 1
    for s in range(c):
        if reach[s]: inS[s] = 1
    assert not inS[c - 1]
    q = -(-c // m); rho = q * m - c
    P, Dq, X, Pset = counts_from_members(inS, m, c, q, rho)
    Lcnt = sum(inS[:c]); n = sum(1 for p in P if p < c)
    W0 = n * Lcnt - q * Dq + rho
    pj = [0] * (q + 1)
    for p in P:
        if p < c: pj[(p + rho) // m] += 1
    Lp = sum((j - 1) * pj[j] for j in range(1, q))
    assert (q, rho, n, W0, Lp) == (4, 3, 2, 1, 1), (q, rho, n, W0, Lp)
    assert W0 - rho + n * Lp == 0 == Bfun(4, 2)
    print("witness checks OK (Bacher, strong (20,3), general <5,7>_17)")

if __name__ == "__main__":
    check_criterion()
    check_binomial_lemma()
    check_band_enum()
    check_suffix_nonattainment()
    check_shifted()
    check_witnesses()
    print("ALL ANALYTIC CHECKS PASSED")

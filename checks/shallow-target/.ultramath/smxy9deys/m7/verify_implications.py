#!/usr/bin/env python3
"""Exact integer verifier for the implication/reduction package (member m7).

Checks, with Python integers only (no floating point):
  1. All profile/Kunz identities and implication-slack identities on
     exhaustive Kunz boxes and deterministic random semigroups.
  2. The exact equivalence of the completion-inequality formulations with
     W >= 0, and all pointwise implication thresholds among:
       F  (W >= 0 / completion inequality / Wilf),
       B  (deficit inequality e*D_q >= s*q, node 2),
       C  (Criterion (C) with D = sum (q-1-i) alpha_i, node 3),
       E  (W_0 >= -p_q, cand_d7),
       Cs (the misstated Criterion (C) with D = m-e).
  3. The explicit counterexample family to the D=m-e reading:
       S_t = <9, 9t+1, 9t+3, 9t+4>,  t >= 6,
     reconstructed from generators (Dijkstra Apery + brute-force membership),
     with q=2t, rho=0, |L|=5t, e=4, n=4, p_q=0, alpha_t=3, alpha_{2t}=5,
     Sigma=3, D=3(t-1), W=2t, slack_Cprofile=8t-12>0, slack_C(m-e)=20-4t<0.
  4. Consistency checks against two recorded examples.

Usage: python3 verify_implications.py
Exit status 0 and final line "ALL IMPLICATION CHECKS PASSED" iff all pass.
"""
import heapq
import math
import random
import sys


# ---------------------------------------------------------------- generation
def gen_kunz(m, Q):
    """All valid Kunz vectors x[1..m-1] in {1,...,Q} (q>=2 filtered later)."""
    x = [0] * m
    out = []

    def rec(i):
        if i == m:
            out.append(tuple(x[1:]))
            return
        for v in range(1, Q + 1):
            x[i] = v
            ok = True
            for a in range(1, i // 2 + 1):
                if x[a] + x[i - a] < v:
                    ok = False
                    break
            if ok:
                for a in range(1, i + 1):
                    s = a + i
                    if s >= m and x[a] + v + 1 < x[s - m]:
                        ok = False
                        break
            if ok:
                rec(i + 1)
        x[i] = 0

    rec(1)
    return out


def valid_kunz(k):
    m = len(k) + 1
    for i in range(1, m):
        for j in range(i, m):
            r = (i + j) % m
            if r == 0:
                continue
            eps = 1 if i + j >= m else 0
            if k[i - 1] + k[j - 1] + eps < k[r - 1]:
                return False
    return True


# ---------------------------------------------------------------- invariants
def invariants(k):
    """All semigroup invariants from a valid Kunz vector k[1..m-1], q>=2.

    Returns a dict; every returned quantity is asserted against its definition
    and against the exact identities used in the report.
    """
    m = len(k) + 1
    q = max(k)
    assert q >= 2, ("q>=2 expected", m, k)
    assert valid_kunz(k), ("invalid Kunz vector", m, k)

    kk = [0] + list(k)
    w = [0] + [r + m * kk[r] for r in range(1, m)]
    wmax = max(w)

    rmax = max(r for r in range(1, m) if kk[r] == q)
    rho = m - 1 - rmax
    c = q * m - rho
    assert rho == (q * m - c)
    assert c == wmax - m + 1, (m, k, c, wmax)
    assert 0 <= rho <= m - 1

    g = sum(k)
    L = c - g  # = 0 + sum_r (number of elements of S in [0,c) residue r)

    # Decomposable nonzero Apery elements
    dec = [False] * m
    for a in range(1, m):
        for b in range(a, m):
            s = w[a] + w[b]
            r = s % m
            if r != 0 and s == w[r]:
                dec[r] = True
    s = sum(1 for r in range(1, m) if dec[r])
    e = m - s
    P = [m] + [w[r] for r in range(1, m) if not dec[r]]
    assert len(P) == e
    assert all(m <= p < c + m for p in P), (m, k, P, c)
    n = sum(1 for p in P if p < c)
    pq = sum(1 for p in P if p >= c)
    assert n + pq == e

    # Alpha levels (alpha[1..q]); alpha_q counts X_q \ P (decomposables in I_q)
    alpha = [0] * (q + 1)
    for r in range(1, m):
        wr = w[r]
        j = (wr + rho) // m
        assert j * m - rho <= wr < (j + 1) * m - rho
        assert 1 <= j <= q, (m, k, r, wr, j)
        if j <= q - 1:
            alpha[j] += 1
        else:
            if dec[r]:
                alpha[q] += 1
    # Primitive level counts p_j (including m at level 1)
    plev = [0] * (q + 1)
    for p in P:
        j = (p + rho) // m
        assert j * m - rho <= p < (j + 1) * m - rho
        assert 1 <= j <= q
        plev[j] += 1
    assert sum(plev[1:q]) == n and plev[q] == pq

    Sigma = sum(alpha[1:q])
    Dprof = sum((q - 1 - i) * alpha[i] for i in range(1, q - 1))
    alpha_q = alpha[q]
    dq = 1 + Sigma + alpha_q

    # Exact identities
    assert L == q + Sigma + Dprof, (m, k, L, q + Sigma + Dprof)
    assert m == 1 + Sigma + alpha_q + pq, (m, k, m, 1 + Sigma + alpha_q + pq)
    assert e == n + pq, (m, k, e, n + pq)
    assert dq == m - pq, (m, k, dq, m - pq)
    assert s == m - e == 1 + Sigma + alpha_q - n, (m, k, s, m - e)
    Dq = sum(q - kk[r] for r in range(1, m))
    assert Dq == L - q + rho == Sigma + Dprof + rho, (m, k, Dq, L - q + rho)
    Delta = L - q

    W = e * L - c
    W0 = n * L - q * dq + rho
    assert W == e * Delta - s * q + rho, (m, k, W, e * Delta - s * q + rho)
    assert W == e * Dq - s * q - (e - 1) * rho, (m, k, W, e * Dq - s * q - (e - 1) * rho)
    assert W == (e - q) * Sigma + e * Dprof + q * (n - 1 - alpha_q) + rho
    assert W == W0 + pq * (L - q), (m, k, W, W0 + pq * (L - q))
    assert W0 == n * L - c + q * pq, (m, k, W0, n * L - c + q * pq)
    # Completion identity: q W = |L| W0 - (|L|-q)(n|L|-c)
    assert q * W == L * W0 - (L - q) * (n * L - c), (m, k, q * W, L * W0 - (L - q) * (n * L - c))
    # Completion inequality residual and equivalence to W>=0
    comp_res = L * W0 - (L - q) * (n * L - c)
    assert comp_res == q * W
    # Alternative axiom-path CompletionInequality: W0<0 -> -W0 <= p_q(L-q)
    # i.e. W0 + p_q(L-q) = W >= 0.  (No branch needed: identity W=W0+p_q(L-q).)

    # Slacks of the statements: statement holds iff its slack >= 0
    sF = W
    sB = W + (e - 1) * rho
    assert sB == e * Dq - s * q
    sC = W - (e - q) * Sigma
    assert sC == e * Dprof + q * (n - 1) + rho - q * alpha_q
    sE = W0 + pq
    assert sE == W - pq * (L - q - 1)

    # Exact slack comparison identities (the implication thresholds)
    assert sB - sF == (e - 1) * rho
    assert sC - sF == (q - e) * Sigma
    assert sC - sB == (q - e) * Sigma - (e - 1) * rho
    assert sE - sF == -pq * (L - q - 1)

    slack_Cs = e * s + q * (n - 1) + rho - q * alpha_q
    assert slack_Cs == e * (m - e) + q * (n - 1) + rho - q * alpha_q
    assert slack_Cs == q * Sigma + (e - q) * s + rho
    assert slack_Cs - sC == e * (s - Dprof), (m, k)

    return dict(m=m, q=q, rho=rho, c=c, g=g, L=L, w=w, e=e, s=s, n=n, pq=pq,
                P=P, alpha=alpha, plev=plev, Sigma=Sigma, Dprof=Dprof,
                alpha_q=alpha_q, dq=dq, Dq=Dq, Delta=Delta, W=W, W0=W0,
                sF=sF, sB=sB, sC=sC, sE=sE, slack_Cs=slack_Cs,
                comp_res=comp_res)


# ------------------------------------------------------- from generators
def apery_from_gens(m, gens):
    INF = 10 ** 18
    dist = [INF] * m
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d != dist[r]:
            continue
        for g in gens:
            nr = (r + g) % m
            nd = d + g
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    if any(x >= INF for x in dist):
        return None
    return dist


def reachable_set(gens, N):
    reach = [False] * (N + 1)
    reach[0] = True
    for i in range(N + 1):
        if reach[i]:
            for g in gens:
                if i + g <= N:
                    reach[i + g] = True
    return reach


def invariants_from_generators(gens, verify_membership=True, check_minimal=None):
    """Compute invariants from an explicit generator list by Dijkstra Apery,
    optionally cross-checking conductor/membership/minimality by brute force."""
    gens = sorted(set(gens))
    m = gens[0]
    assert m >= 2 and math.gcd(*gens) == 1
    w = apery_from_gens(m, gens)
    assert w is not None
    k = tuple((w[r] - r) // m for r in range(1, m))
    inv = invariants(k)
    assert inv['m'] == m
    assert inv['w'] == w, (inv['w'], w)
    if verify_membership:
        N = inv['c'] + inv['m']
        reach = reachable_set(gens, N)
        c = inv['c']
        assert not reach[c - 1], ("conductor-1 reachable", gens, c)
        assert all(reach[x] for x in range(c, c + m)), ("non-reachable above c", gens, c)
        # Ap = minimal reachable in each residue class
        for r in range(m):
            first = min(x for x in range(r, N + 1, m) if reach[x])
            assert first == w[r], ("apery mismatch", gens, r, first, w[r])
        if check_minimal is not None:
            assert set(inv['P']) == set(check_minimal), ("P mismatch", inv['P'], check_minimal)
    return inv


def random_semigroup(rng, mmin=20, mmax=120, maxgens=8):
    m = rng.randint(mmin, mmax)
    ng = rng.randint(1, maxgens - 1)
    gens = [m] + [rng.randint(m + 1, 6 * m) for _ in range(ng)]
    gens = sorted(set(gens))
    g = 0
    for x in gens:
        g = math.gcd(g, x)
    if g != 1:
        return None
    w = apery_from_gens(m, gens)
    if w is None:
        return None
    k = []
    for r in range(1, m):
        if (w[r] - r) % m != 0:
            return None
        kv = (w[r] - r) // m
        if kv < 1:
            return None
        k.append(kv)
    k = tuple(k)
    if not valid_kunz(k):
        return None
    return k


def main():
    # ---------------------------------------------------------- exhaustive box
    box_count = 0
    box_q4 = 0
    eq_count = 0
    eq_all_rho0_por_s = True
    min_slacks = {}
    min_slacks_q4 = {}
    witnesses_sign = {}
    for m in range(2, 9):
        Q = 6 if m <= 8 else 5
        for k in gen_kunz(m, Q):
            if max(k) < 2:
                continue
            inv = invariants(k)
            box_count += 1
            if inv['q'] >= 4:
                box_q4 += 1
                # Data-level consequence checks of (4.2) / the implication map
                if inv['sB'] >= 0 and (inv['q'] - inv['e']) * inv['Sigma'] >= (inv['e'] - 1) * inv['rho']:
                    assert inv['sC'] >= 0, ("B=>C condition failed", m, k)
                if inv['sC'] >= 0 and (inv['e'] - 1) * inv['rho'] >= (inv['q'] - inv['e']) * inv['Sigma']:
                    assert inv['sB'] >= 0, ("C=>B condition failed", m, k)
                if inv['sC'] >= 0 and inv['e'] >= inv['q']:
                    assert inv['W'] >= 0, ("C&e>=q => F failed", m, k)
                if inv['sB'] >= 0 and inv['rho'] == 0:
                    assert inv['W'] >= 0, ("B&rho=0 => F failed", m, k)
                if inv['sE'] >= 0:
                    assert inv['W'] >= 0, ("E=>F failed", m, k)
                if inv['W'] >= 0 and (inv['e'] <= inv['q']):
                    assert inv['sC'] >= 0, ("F&e<=q => C failed", m, k)
            for name in ('sF', 'sB', 'sC', 'sE', 'slack_Cs'):
                val = inv[name]
                if name not in min_slacks or val < min_slacks[name][0]:
                    min_slacks[name] = (val, (m, inv['q'], inv['rho'], k))
                if inv['q'] >= 4:
                    if name not in min_slacks_q4 or val < min_slacks_q4[name][0]:
                        min_slacks_q4[name] = (val, (m, inv['q'], inv['rho'], k))
            if inv['sB'] == 0:
                eq_count += 1
                if not (inv['rho'] == 0 and (inv['e'] == 2 or inv['s'] == 0)):
                    eq_all_rho0_por_s = False
            # store sign witnesses of Dprof - s
            sig = (inv['Dprof'] - inv['s'] > 0) - (inv['Dprof'] - inv['s'] < 0)
            if sig not in witnesses_sign:
                witnesses_sign[sig] = (m, inv['q'], inv['e'], inv['s'], inv['Dprof'], k)
    print("exhaustive box: Kunz vectors (q>=2) checked =", box_count,
          "; q>=4 =", box_q4)
    assert box_count == 66486, box_count  # sanity on box size
    assert eq_all_rho0_por_s, "equality classification pattern failed in box"
    print("box equality cases of B (e*D_q=s*q):", eq_count,
          "; all have rho=0 and (e=2 or s=0):", eq_all_rho0_por_s)
    for name in ('sF', 'sB', 'sC', 'sE', 'slack_Cs'):
        val, arg = min_slacks[name]
        v4, a4 = min_slacks_q4[name]
        print("  min %-8s = %d (all q; at (m,q,rho)=%s) | min q>=4 = %d at (m,q,rho)=%s k=%s" % (
            name, val, arg[:3], v4, a4[:3], a4[3]))
    print("  sign witnesses of Dprof - s:", witnesses_sign)
    assert 1 in witnesses_sign and -1 in witnesses_sign

    # ---------------------------------------------------------- random sample
    rng = random.Random(20261222)
    rand_checked = 0
    rand_q4 = 0
    for _ in range(4000):
        k = random_semigroup(rng)
        if k is None:
            continue
        inv = invariants(k)
        rand_checked += 1
        if inv['q'] >= 4:
            rand_q4 += 1
        # Data-level implication sanity checks (the identities are asserted in invariants)
        if inv['sE'] >= 0:
            assert inv['W'] >= 0, ("E=>F failed on sample", k)
        if inv['sC'] >= 0 and inv['e'] >= inv['q']:
            assert inv['W'] >= 0, ("C&e>=q => F failed", k)
        if inv['sB'] >= 0 and inv['rho'] == 0:
            assert inv['W'] >= 0, ("B&rho=0 => F failed", k)
        if inv['sE'] >= 0 and inv['e'] <= inv['q']:
            assert inv['sC'] >= 0, ("E&e<=q => C failed", k)
        if inv['sC'] >= 0 and inv['rho'] == 0 and inv['e'] <= inv['q']:
            assert inv['sB'] >= 0, ("C&(q-e)Sigma<= (e-1)rho failed", k)
    print("random semigroups checked =", rand_checked, "; q>=4 =", rand_q4)
    assert rand_checked > 1000

    # ------------------------------------------------- explicit C_s family
    print("counterexample family S_t = <9, 9t+1, 9t+3, 9t+4>:")
    for t in range(6, 41):
        gens = [9, 9 * t + 1, 9 * t + 3, 9 * t + 4]
        inv = invariants_from_generators(gens, verify_membership=True,
                                         check_minimal=gens)
        assert inv['m'] == 9
        assert inv['q'] == 2 * t
        assert inv['rho'] == 0
        assert inv['c'] == 18 * t
        assert inv['L'] == 5 * t
        assert inv['e'] == 4
        assert inv['n'] == 4
        assert inv['pq'] == 0
        assert inv['s'] == 5
        assert inv['Sigma'] == 3
        assert inv['alpha'][t] == 3
        assert inv['alpha'][2 * t] == 5
        assert inv['Dprof'] == 3 * (t - 1)
        assert inv['Dq'] == 3 * t
        assert inv['W'] == 2 * t
        assert inv['W'] > 0
        assert inv['sC'] == 8 * t - 12
        assert inv['sC'] > 0
        assert inv['slack_Cs'] == 20 - 4 * t
        assert inv['slack_Cs'] < 0
        assert inv['sB'] == 2 * t
        if t == 6:
            print("  witness t=6: gens=%s c=%d q=%d rho=%d |L|=%d e=%d n=%d p_q=%d" % (
                gens, inv['c'], inv['q'], inv['rho'], inv['L'], inv['e'],
                inv['n'], inv['pq']))
            print("    alpha[t]=%d alpha[q]=%d Sigma=%d Dprof=%d Dq=%d s=%d W=%d W0=%d" % (
                inv['alpha'][t], inv['alpha'][2 * t], inv['Sigma'],
                inv['Dprof'], inv['Dq'], inv['s'], inv['W'], inv['W0']))
            print("    Cprofile slack = %d (= q*alpha_q? LHS=%d RHS=%d)" % (
                inv['sC'], inv['q'] * inv['alpha'][2 * t],
                inv['e'] * inv['Dprof'] + inv['q'] * (inv['n'] - 1) + inv['rho']))
            print("    C(D=m-e) slack = %d < 0 (LHS=%d RHS=%d)" % (
                inv['slack_Cs'], inv['q'] * inv['alpha'][2 * t],
                inv['e'] * inv['s'] + inv['q'] * (inv['n'] - 1) + inv['rho']))
            print("    deficit slack = %d = W > 0; completion residual = %d = qW" % (
                inv['sB'], inv['comp_res']))
    print("  verified t=6..40: slack_Cs=20-4t<0, Cprofile slack=8t-12>0, W=2t>0")

    # ----------------------------------------------- recorded consistency
    # (a) <13,21,23,24,30>: alpha=(1,0,3,1,8), D=3, n=e=5, 4*alpha_4=32>28
    inv = invariants_from_generators([13, 21, 23, 24, 30],
                                     verify_membership=True)
    assert inv['q'] == 4 and inv['rho'] == 10 and inv['L'] == 11
    assert inv['e'] == 5 and inv['n'] == 5 and inv['Dprof'] == 3
    assert inv['alpha'][1:] == [0, 3, 1, 8]
    assert 4 * inv['alpha'][4] == 32 > 4 * (inv['Dprof'] + inv['n'] - 1) == 28
    print("record check <13,21,23,24,30>: q=4 rho=10 L=11 e=n=5 D=3 alpha_4=8; "
          "alpha_q<=D+n-1 fails 8>7: OK")

    # (b) profile-relaxation dead end q=4, alpha=(1,5,0), alpha_4=23, n=5, p=0
    q = 4
    alpha = [0, 1, 5, 0, 23]
    n = 5
    pq = 0
    e = n + pq
    Sigma = 1 + 5 + 0
    Dprof = 2 * 1 + 1 * 5
    m = 1 + Sigma + alpha[4] + pq
    L = q + Sigma + Dprof
    W = (e - q) * Sigma + e * Dprof + q * (n - 1 - alpha[4])
    assert (m, L, W) == (30, 17, -35)
    print("record check profile relaxation: m=30 L=17 W=-35: OK")
    # It violates C (slack -41) to no surprise; C + e>=q would force W>=0.
    assert e * Dprof + q * (n - 1) - q * alpha[4] == -41

    # --------------------------------------- node-4/T notation audit
    # S=<3,4>, E=4+S is a proper S-ideal with minimal ideal generator B={4},
    # r=1.  T={0} u E is a numerical semigroup with c_T=c+alpha=10 and
    # |L(T)|=ell_E+1=4, but e(T)=4 != e+r=3.  The algebraic equivalence
    # slack = (e+r)(2 ell_E + delta) - 2 c_T is exact.
    sgens = [3, 4]
    invS = invariants_from_generators(sgens, verify_membership=True,
                                      check_minimal=sgens)
    assert invS['m'] == 3 and invS['c'] == 6 and invS['e'] == 2
    assert invS['P'] == [3, 4] and invS['L'] == 3 and invS['W'] == 0
    B = [4]
    r = 1
    bound = 40
    reachS = reachable_set(sgens, bound)

    def memS(x):
        return 0 <= x <= bound and reachS[x]

    def memE(x):
        return x >= B[0] and memS(x - B[0])

    def memT(x):
        return x == 0 or memE(x)

    # T closed under addition on the checked window
    for x in range(bound // 2 + 1):
        if memT(x):
            for y in range(x, bound - x + 1):
                if memT(y):
                    assert memT(x + y), ("T not closed", x, y)
    gapsT = [x for x in range(bound + 1) if not memT(x)]
    cT = max(gapsT) + 1
    assert cT == 10 and all(memT(x) for x in range(cT, bound + 1))
    mT = min(x for x in range(1, bound + 1) if memT(x))
    PT = [x for x in range(1, cT + mT + 1)
          if memT(x) and not any(memT(a) and memT(x - a) for a in range(1, x))]
    eT = len(PT)
    assert mT == 4 and PT == [4, 7, 10, 13] and eT == 4
    Dlist = [x for x in range(bound + 1) if memS(x) and not memE(x)]
    delta = len(Dlist)
    maxD = max(Dlist)
    F_S = invS['c'] - 1
    alpha_ideal = max(0, maxD - F_S)
    ell_E = invS['L'] + alpha_ideal - delta
    L_T = sum(1 for x in range(cT) if memT(x))
    assert delta == 4 and maxD == 9 and alpha_ideal == 4
    assert cT == invS['c'] + alpha_ideal == 10
    assert ell_E == 3 and L_T == ell_E + 1 == 4
    assert eT == 4 and eT != invS['e'] + r == 3  # e(T)=e+r FAILS here
    slack_orig = (2 * r * invS['L'] + 2 * (invS['e'] + r - 1) * alpha_ideal
                  + 2 * invS['W'] - (invS['e'] + r) * delta)
    slack_equiv = (invS['e'] + r) * (2 * ell_E + delta) - 2 * cT
    assert slack_orig == slack_equiv == 10 >= 0
    print("node-4 audit: S=<3,4>, E=4+S, r=1 gives T={0}uE with c_T=10=c+alpha, "
          "|L(T)|=4=ell_E+1, but e(T)=4 != e+r=3; algebraic slack identity "
          "2rL+2(e+r-1)alpha+2W-(e+r)delta = (e+r)(2ell_E+delta)-2c_T = 10: OK")

    print("ALL IMPLICATION CHECKS PASSED")
    return 0


if __name__ == '__main__':
    sys.exit(main())

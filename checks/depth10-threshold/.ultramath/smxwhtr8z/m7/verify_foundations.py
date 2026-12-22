#!/usr/bin/env python3
"""Independent exact-integer audit of the top-heavy foundations (d7 / m7).

Everything here is written from the definitions in the task statement, with
exact Python integers only (no floats, no fractions needed).

Parts
  A. Exact enumeration of numerical semigroups via Kunz coordinates (complete
     for bounded multiplicity / bounded Kunz coordinates); all invariants
     m, c, q, rho, P, e, L, n, X_j, alpha_j, p_j, D, d_q, H, W0, W are
     computed FROM THE DEFINITIONS (membership x in S iff x >= w[x % m]),
     then compared with the claimed identities.
  B. Exhaustive verification of the exact p_q-interval criterion (Theorem 3.1
     of results/near-miss-topheavy.md, member m6): the ceil/floor formula is
     compared with brute force over (p_q, rho) on a full parameter box, and
     the algebra A = A_0 - p(H+delta-1), B = B_0 - p*delta, W = rho - A,
     W(T) = rho - B is checked symbolically/identically.
  C. Truncation T = (S cap [0,c-m)) u [c-m, inf): q(T)=q-1, same m, rho,
     |L(T)| = |L| - H, e(T) = e + alpha_q, p_{q-1}(T) = p_{q-1}+p_q+alpha_q,
     W(S) - W(T) = e H - m - alpha_q |L(T)|, and the identity
     H = n + sum_{j=2}^{q-1}(alpha_j - p_j), alpha_1 = p_1 - 1.
  D. delta >= floor(q/2) - 1 for every semigroup with alpha_q >= 1.

Usage:  python3 verify_foundations.py            (fast: default bounds)
        python3 verify_foundations.py --big      (larger Kunz boxes)
Exit code 0 iff every check passes.  Prints a summary with counts.
"""
from __future__ import annotations
import itertools
import sys

# ----------------------------------------------------------------------------
# A. Semigroups from Kunz coordinates, invariants from the definitions
# ----------------------------------------------------------------------------

def kunz_valid(m, k):
    """k is a list of length m-1 with k[r-1] = k_r (Kunz coordinate of r)."""
    if m < 2:
        return True
    for r in range(1, m):
        if k[r - 1] < 1:
            return False
    for i in range(1, m):
        for j in range(1, m):
            s = i + j
            if s < m:
                if k[i - 1] + k[j - 1] < k[s - 1]:
                    return False
            elif s > m:
                if k[i - 1] + k[j - 1] + 1 < k[s - m - 1]:
                    return False
            # s == m: k_i + k_j + 1 >= k_0 = 0 automatically
    return True


def apery_from_kunz(m, k):
    return [0] + [r + m * k[r - 1] for r in range(1, m)]


def all_kunz(m, K):
    """All valid Kunz vectors of multiplicity m with 1 <= k_r <= K."""
    if m == 1:
        yield []
        return
    # naive but pruned backtracking: assign k_1..k_{m-1}, check pairs already fixed
    k = [0] * (m - 1)
    def ok_partial(r):
        """Check all Kunz conditions whose involved coordinates are all <= r."""
        for i in range(1, r + 1):
            for j in range(1, r + 1):
                s = i + j
                if s <= r:                       # s < m automatically since r <= m-1
                    if k[i - 1] + k[j - 1] < k[s - 1]:
                        return False
                elif s > m and s - m <= r:       # wrapped condition
                    if k[i - 1] + k[j - 1] + 1 < k[s - m - 1]:
                        return False
        return True

    def rec(pos):
        if pos == m - 1:
            yield list(k)
            return
        r = pos + 1
        for v in range(1, K + 1):
            k[pos] = v
            if ok_partial(r):
                yield from rec(pos + 1)
    yield from rec(0)


def invariants_from_apery(w, m):
    """All invariants computed from the definitions (membership x in S iff x >= w[x % m])."""
    if m == 1:
        return None
    assert w[0] == 0

    def mem(x):
        return x >= w[x % m]

    c = max(w) - m + 1                     # conductor: c-1 = F = max Ap - m
    assert not mem(c - 1) and all(mem(x) for x in range(c, c + m))
    # minimal generators: x in Ap\{0} not a sum of two nonzero Ap elements
    nz = sorted(set(w) - {0})
    nzset = set(nz)
    P = [m]
    for x in nz:
        if x == 0:
            continue
        decomposable = False
        for u in nz:
            if 2 * u > x:
                break
            if (x - u) in nzset:
                decomposable = True
                break
        if not decomposable:
            P.append(x)
    P = sorted(set(P))
    Pset = set(P)
    e = len(P)
    q = (c + m - 1) // m
    rho = q * m - c
    assert 0 <= rho <= m - 1
    L = sum(1 for x in range(c) if mem(x))
    n = sum(1 for p in P if p < c)
    # D = S^* + S^*, D cap I_q ; d_q = |D cap I_q| = m - p_q
    # top level I_q = [c, c+m)
    Pq = [p for p in P if c <= p < c + m]
    p_q = len(Pq)
    D_q = []
    for x in range(c, c + m):
        # x in D iff x = a+b with a,b in S^*
        ok = False
        for a in range(1, x // 2 + 1):
            if mem(a) and mem(x - a):
                ok = True
                break
        if ok:
            D_q.append(x)
    d_q = len(D_q)
    alpha = [0] * (q + 1)
    pprof = [0] * (q + 1)
    for x in w:
        j = (x + rho) // m
        if j <= q - 1:
            alpha[j] += 1
        elif j == q and x not in Pset:      # x in X_q \ P
            alpha[q] += 1
    for x in P:
        j = (x + rho) // m
        if 1 <= j <= q:
            pprof[j] += 1
    H = sum(alpha[:q])
    W0 = n * L - q * d_q + rho
    W = e * L - c
    return dict(m=m, c=c, q=q, rho=rho, P=P, e=e, L=L, n=n, p_q=p_q,
                d_q=d_q, D_q=D_q, alpha=alpha, p=pprof, H=H, W0=W0, W=W)


def truncate(w, m):
    """T = (S cap [0,c-m)) u [c-m, inf): Ap(T,m) = min(w[r], c-m + ((r-(c-m)) mod m))."""
    c = max(w) - m + 1
    cT = c - m
    wT = [min(w[r], cT + ((r - cT) % m)) for r in range(m)]
    return wT


def check_semigroup(w, m, stats):
    I = invariants_from_apery(w, m)
    if I is None:
        return
    q, rho, L, n, e, alpha, p, H = (I['q'], I['rho'], I['L'], I['n'],
                                   I['e'], I['alpha'], I['p'], I['H'])
    stats['semigroups'] += 1
    if q < 2:
        stats['q_lt2'] += 1
        return
    # ---- identities of the level/Apery calculus (valid for q >= 2) ----
    assert alpha[0] == 1
    assert H == I['d_q'] - alpha[q], (w, m, H, I['d_q'], alpha[q])
    assert I['d_q'] == m - I['p_q']
    assert sum(p[1:q]) == n
    assert e == n + I['p_q']
    assert L == sum((q - i) * alpha[i] for i in range(q)), (w, m, L, alpha, q)
    assert I['W0'] == n * L - q * I['d_q'] + rho
    assert I['W'] == e * L - I['c']
    assert I['W'] == I['W0'] + I['p_q'] * (L - q)
    assert I['m'] == H + alpha[q] + I['p_q']
    if q >= 2:
        assert alpha[1] == p[1] - 1
        if q >= 2:
            assert all(alpha[j] >= p[j] for j in range(2, q))
        Dsum = sum(alpha[j] - p[j] for j in range(2, q))
        assert H == n + Dsum, (w, m, H, n, Dsum)
        LT = (q - 1) + sum((q - 1 - i) * alpha[i] for i in range(1, q - 1))
        assert LT == L - H
        # corrected |L(T)| bound
        assert LT >= 1 + sum((q - 1 - j) * p[j] for j in range(1, q - 1))
        stats['q_ge2'] += 1
    # ---- truncation identities (valid for q >= 3; q(T) = q-1 >= 2) ----
    if q < 3:
        stats['q2_boundary'] += 1
        return
    wT = truncate(w, m)
    IT = invariants_from_apery(wT, m)
    if IT is not None:
        assert IT['q'] == q - 1, (w, m, q, IT['q'])
        assert IT['rho'] == rho
        assert IT['L'] == L - H, (w, m, IT['L'], L, H)
        assert IT['e'] == e + alpha[q]
        if q >= 2:
            assert IT['p'][q - 1] == p[q - 1] + I['p_q'] + alpha[q] if q - 1 <= q else True
            assert IT['alpha'][q - 1] == alpha[q - 1] - p[q - 1]
        assert I['W'] - IT['W'] == e * H - m - alpha[q] * IT['L'], (w, m)
        stats['trunc'] += 1
        # ---- p_q criterion algebra ----
        D = H - n
        delta = IT['L'] - (q - 1)
        assert delta >= 0
        A = q * m - e * L
        B = (q - 1) * m - (e + alpha[q]) * IT['L']
        assert I['W'] == rho - A
        assert IT['W'] == rho - B
        A0 = (q - n) * D + q * alpha[q] - n * (n - 1 + delta)
        B0 = (q - 1) * D - (n + alpha[q]) * delta
        assert A == A0 - I['p_q'] * (H + delta - 1)
        assert B == B0 - I['p_q'] * delta
        assert A0 - B0 == alpha[q] * (q + delta) - (n - 1) * H
        stats['criterion_algebra'] += 1
        if alpha[q] >= 1:
            assert IT['L'] >= q + q // 2 - 2, (q, IT['L'])
            stats['top_heavy'] += 1
        # ---- criterion instance check at the semigroup's own parameters ----
        # (valid when H >= 2, which holds iff n + D >= 2)
        if H >= 2:
            res = criterion_formula(q, n, H, delta, alpha[q])
            assert res is not None
            pmin, pmax, A0c, B0c = res
            assert A0c == A0 and B0c == B0
            admissible = max(0, B) <= min(A - 1, m - 1)
            in_interval = (pmin <= I['p_q'] <= pmax)
            assert admissible == in_interval, (w, m, q, n, H, delta, alpha[q], pmin, pmax)
            stats['criterion_instance'] += 1


# ----------------------------------------------------------------------------
# B. Exhaustive check of the criterion formula against brute force
# ----------------------------------------------------------------------------

def cdiv(a, b):
    """ceiling of a/b for b > 0, exact integers."""
    return -((-a) // b)


def criterion_formula(q, n, H, delta, aq):
    D = H - n
    A0 = (q - n) * D + q * aq - n * (n - 1 + delta)
    B0 = (q - 1) * D - (n + aq) * delta
    m0 = H + aq
    pmin = max(0, cdiv(B0 - m0 + 1, delta + 1))
    denA = H + delta - 1
    denAB = H - 1
    if denA <= 0 or denAB <= 0:
        return None
    pmax = min((A0 - 1) // denA, (A0 - B0 - 1) // denAB)
    return pmin, pmax, A0, B0


def brute_feasible(q, n, H, delta, aq, p_bound):
    """Exists p in [0, p_bound] and rho with W<0<=W(T) (identities by definition)."""
    D = H - n
    LT = q - 1 + delta
    L = H + LT
    for p in range(p_bound + 1):
        m = H + aq + p
        e = n + p
        A = q * m - e * L
        B = (q - 1) * m - (e + aq) * LT
        if max(0, B) <= min(A - 1, m - 1):
            return True, p
    return False, None


def check_criterion_box(qs, ns, Ds, deltas, aqs):
    checked = 0
    feasible = 0
    for q in qs:
        for n in ns:
            for D in Ds:
                H = n + D
                for delta in deltas:
                    for aq in aqs:
                        res = criterion_formula(q, n, H, delta, aq)
                        assert res is not None, (q, n, H, delta, aq)
                        pmin, pmax, A0, B0 = res
                        crit = (pmin <= pmax)
                        # brute force: p never exceeds max(pmax,0) if crit; if not crit
                        # we must search a generous bound to be sure infeasible.
                        bound = max(pmax, 0) + 5
                        # the feasibility predicate is monotone-testable: check all p in [0,bound]
                        b, pw = brute_feasible(q, n, H, delta, aq, bound)
                        assert crit == b, (q, n, H, delta, aq, pmin, pmax, b)
                        checked += 1
                        if crit:
                            feasible += 1
                            assert pmin >= 0 and pmax >= pmin
                            # every p in [pmin,pmax] is feasible, none outside in [0,bound]
                            for p in range(0, bound + 1):
                                mm = H + aq + p
                                ee = n + p
                                LT = q - 1 + delta
                                L = H + LT
                                A = q * mm - ee * L
                                B = (q - 1) * mm - (ee + aq) * LT
                                feas = max(0, B) <= min(A - 1, mm - 1)
                                assert feas == (pmin <= p <= pmax), (q, n, H, delta, aq, p, pmin, pmax)
                            # the consequences A0>=1, A0>B0, (3.5),(3.6) at p=0
                            assert A0 >= 1 and A0 > B0
                            assert (q - n) * D + q * aq >= n * (n - 1 + delta) + 1
                            assert aq * (q + delta) > (n - 1) * (n + D)
                            # witness rho = max(0,B) at p = pmin
                            p = pmin
                            mm = H + aq + p
                            ee = n + p
                            A = q * mm - ee * L
                            B = (q - 1) * mm - (ee + aq) * LT
                            rho = max(0, B)
                            assert 0 <= rho <= mm - 1
                            assert rho - A < 0 <= rho - B
    return checked, feasible


# ----------------------------------------------------------------------------
# C. main
# ----------------------------------------------------------------------------

def main():
    big = '--big' in sys.argv
    stats = dict(semigroups=0, q_lt2=0, q2_boundary=0, q_ge2=0, trunc=0, criterion_algebra=0, top_heavy=0, criterion_instance=0)
    print("== Part A/C: semigroups from Kunz boxes, invariants from definitions ==")
    boxes = [(3, 6), (4, 5), (5, 4), (6, 3)] if not big else \
            [(3, 8), (4, 7), (5, 5), (6, 4), (7, 3)]
    for (m, K) in boxes:
        cnt = 0
        for k in all_kunz(m, K):
            w = apery_from_kunz(m, k)
            check_semigroup(w, m, stats)
            cnt += 1
        print(f"  m={m} K={K}: {cnt} Kunz vectors checked")
    print("  totals:", stats)
    assert stats['semigroups'] > 0

    print("== Part B: exhaustive criterion box ==")
    if not big:
        qs, ns, Ds, deltas, aqs = range(4, 9), range(2, 8), range(0, 7), range(0, 9), range(1, 16)
    else:
        qs, ns, Ds, deltas, aqs = range(4, 11), range(2, 9), range(0, 9), range(0, 11), range(1, 21)
    checked, feasible = check_criterion_box(qs, ns, Ds, deltas, aqs)
    print(f"  tuples checked: {checked}; feasible: {feasible}")
    print("ALL FOUNDATION CHECKS PASSED")


if __name__ == '__main__':
    main()

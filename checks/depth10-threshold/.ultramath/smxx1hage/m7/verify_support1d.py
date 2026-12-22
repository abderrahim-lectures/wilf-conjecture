#!/usr/bin/env python3
"""Exact verifier for support-{1,d} structural formulas and W_0<0 families.

All arithmetic is Python integer arithmetic (no floats).  Reproduction:
    python3 verify_support1d.py
"""
import heapq, sys
from math import comb
from itertools import combinations_with_replacement

# ----------------------------------------------------------------------------
# Exact numerical-semigroup invariants from generators + conductor
# ----------------------------------------------------------------------------
def apery(m, gens, c):
    """Apéry set of S = <gens> U [c,inf) w.r.t. m (exact Dijkstra)."""
    INF = 10**100
    dist = [INF]*m
    dist[0] = 0
    pq = [(0, 0)]
    gs = sorted(set(g for g in gens if g > 0 and g % m))
    while pq:
        d, u = heapq.heappop(pq)
        if d != dist[u]:
            continue
        for g in gs:
            v = (u + g) % m
            nd = d + g
            if nd < dist[v]:
                dist[v] = nd
                heapq.heappush(pq, (nd, v))
    return [min(dist[i], c + ((i - c) % m)) for i in range(m)]

def invariants(m, gens, c):
    w = apery(m, gens, c)
    def inS(x):
        return x >= 0 and x >= w[x % m]
    assert inS(c) and not inS(c-1), ("not the conductor", m, gens, c)
    for i in range(m):
        assert w[i] == 0 or w[i] >= m, ("multiplicity", m, w[i])
    q = (c + m - 1)//m
    rho = q*m - c
    assert 0 <= rho < m
    maxw = c + m - 1
    assert max(w) == maxw
    # decomposable Apéry elements: w_i = w_a + w_b with a,b != 0
    isAp = {v: True for v in w}
    isSum = set()
    nz = sorted(w[i] for i in range(1, m))
    for i, a in enumerate(nz):
        for b in nz[i:]:
            z = a + b
            if z > maxw:
                break
            if z in isAp:
                isSum.add(z)
    p = [0]*(q+1); alpha = [0]*(q+1); alpha[0] = 1
    # m itself is the only primitive in residue 0 and lies in level 1
    p[1] += 1
    n = 1
    for i in range(1, m):
        x = w[i]
        lev = (x + rho)//m
        assert 1 <= lev <= q, (x, lev, q, rho, m)
        prim = x not in isSum
        if lev <= q-1:
            alpha[lev] += 1
            if prim:
                p[lev] += 1; n += 1
        else:
            if prim:
                p[q] += 1
            else:
                alpha[q] += 1
    dq = sum(alpha)
    assert dq == m - p[q], (dq, m, p[q])
    L = sum((q-j)*alpha[j] for j in range(q))
    W0 = n*L - q*dq + rho
    W = (n + p[q])*L - c
    assert W == W0 + p[q]*(L - q)
    return dict(m=m, c=c, q=q, rho=rho, n=n, p=tuple(p[1:q]), pq=p[q],
                alpha=tuple(alpha[1:q+1]), L=L, dq=dq, W0=W0, W=W)

# ----------------------------------------------------------------------------
# Structural identities and family checks
# ----------------------------------------------------------------------------
def structural_check(r, d):
    """Check the support-{1,d} identities on an invariant record."""
    q, rho, n, p, alpha = r['q'], r['rho'], r['n'], r['p'], r['alpha']
    assert r['p'][d-1] >= 0
    # p_j = 0 except j=1,d; p_1>=1
    for j in range(1, q):
        if j not in (1, d):
            assert p[j-1] == 0, (j, p)
    assert p[0] >= 1
    # b_1 = p_1-1, b_j = alpha_j - p_j (2<=j<=q-1), b_q = alpha_q
    b = [0]*(q+1)
    b[1] = p[0]-1
    for j in range(2, q):
        b[j] = alpha[j-1] - p[j-1]
    b[q] = alpha[q-1]
    assert b[1] >= 0 and all(x >= 0 for x in b)
    assert all(p[j-1] == 0 or b[j] == 0 for j in range(2, q))
    # (re)compute alpha from p,b
    assert alpha[0] == b[1]
    for j in range(2, q):
        assert alpha[j-1] == p[j-1] + b[j]
    assert alpha[q-1] == b[q]
    # expansion of W0-rho
    n2 = sum(p)
    assert n2 == n
    Lp = sum((j-1)*p[j-1] for j in range(1, q))
    assert Lp == (d-1)*p[d-1]
    rhs = n*(n-1)*(q-1) - n*Lp
    for j in range(2, q+1):
        rhs += (n*(q-j)-q)*b[j]
    assert r['W0'] - rho == rhs, (r['W0'], rho, rhs)
    # |L| and d_q in terms of p,b
    assert r['L'] == q + sum((q-j)*alpha[j-1] for j in range(1, q+1))
    assert r['dq'] == 1 + sum(alpha)
    return True

def family_data(d, m, U):
    """S = <m, d*m+u (u in U)> U [(3d+1)m, inf), d>=1."""
    b = len(U); q = 3*d + 1
    gens = [m] + [d*m + u for u in U]
    return gens, q*m, b, q

def check_family(d, m, U, expect_b=None):
    gens, c, b, q = family_data(d, m, U)
    # pigeonhole bound from distinct 3-multiset sums in (3m/2, 2m)
    sums3 = [sum(t) for t in combinations_with_replacement(U, 3)]
    assert len(set(sums3)) == comb(b+2, 3)
    assert all(3*m < 2*s < 4*m for s in sums3)
    assert comb(b+2, 3) <= (m-1)//2
    assert m >= 2*comb(b+2, 3) + 1
    r = invariants(m, gens, c)
    assert r['q'] == q and r['rho'] == 0, (d, m, U, r)
    if d == 1:
        # concentrated case: p_1 = 1+b
        assert r['p'] == (1+b,) + (0,)*(q-2)
        alpha_pred = [0]*(q+1); alpha_pred[0]=1
        alpha_pred[1]=b; alpha_pred[3]=comb(b+1,2); alpha_pred[4]=comb(b+2,3)
    else:
        p_pred = [0]*(q+1); p_pred[1]=1; p_pred[d]=b
        assert r['p'] == tuple(p_pred[1:q])
        alpha_pred = [0]*(q+1); alpha_pred[0]=1
        alpha_pred[d]=b; alpha_pred[2*d+1]=comb(b+1,2); alpha_pred[q]=comb(b+2,3)
    assert r['alpha'] == tuple(alpha_pred[1:q+1]), (d,b,U,r['alpha'],alpha_pred)
    Lpred = q + (2*d+1)*b + d*comb(b+1,2)
    assert r['L'] == Lpred, (r['L'], Lpred)
    dqpred = 1 + b + comb(b+1,2) + comb(b+2,3)
    assert r['dq'] == dqpred
    assert r['W0'] == -comb(b+1,3), (r['W0'], -comb(b+1,3))
    assert r['pq'] == m - r['dq']
    if b >= 3:
        assert r['pq'] >= comb(b+1,3) - b
    else:
        assert r['pq'] >= 1
    assert r['W'] > 0
    structural_check(r, d)
    return r

def is_B3(V):
    sums = {}
    for t in combinations_with_replacement(V, 3):
        s = sum(t)
        if s in sums:
            return False
        sums[s] = t
    return True

def admissible_U(m, U):
    """Conditions (C): m/2 < u < 2m/3, B_3, and triple-offset delta not in U."""
    if not all(2*u > m and 3*u < 2*m for u in U):
        return False
    if not is_B3(U):
        return False
    for t in combinations_with_replacement(U, 3):
        U3 = sum(t)
        if U3 % m == 0:
            continue
        delta = U3 - m  # in (m/2, m) under the interval hypothesis
        if delta in U:
            return False
    return True

def main():
    print("Exact verifier: support-{1,d} structural theory and W_0<0 families")
    # 1. Known support-{1,2} minimal witness (cross-check with corpus)
    r = invariants(14, [14, 36, 37], 98)
    assert r['q'] == 7 and r['rho'] == 0 and r['n'] == 3
    assert r['p'] == (1,2,0,0,0,0) and r['W0'] == -1 and r['W'] == 63
    structural_check(r, 2)
    print("  known support-{1,2} witness <14,36,37> U [98,inf): OK")

    # 2. Universal multiplicity-14 family for every d>=1, U=(8,9)
    for d in range(1, 13):
        r = check_family(d, 14, [8, 9])
        assert r['W'] == 28*d + 7
    print("  universal family S_d=<14,14d+8,14d+9> U [14(3d+1),inf), d=1..12:")
    print("    q=3d+1, rho=0, W0=-1, W=28d+7 exactly")

    # 3. General admissible-U family: d>=2, b=2,3,4 using greedy B_3 sets
    greedy = [0, 1, 4, 13, 32, 71]
    for b in (2, 3, 4):
        V = greedy[:b]
        L = max(V); M = L + 1
        m = 12*M
        U = [7*M + v for v in V]
        assert admissible_U(m, U), (b, m, U)
        for d in (2, 3, 4):
            r = check_family(d, m, U)
        print(f"  admissible U family b={b}, M={M}, m={m}: d=2,3,4 OK (W0={-comb(b+1,3)})")

    # 4. Explicit polynomial-size B_3 construction V_b={i+B i^2+B^2 i^3}
    for b in range(2, 7):
        B = 3*b**3 + 1
        V = [i + B*i*i + B*B*i*i*i for i in range(b)]
        assert is_B3(V), ("B3 failed", b, V)
    print("  explicit B_3 sets V_b={i+B i^2+B^2 i^3}, B=3b^3+1: B_3 verified for b=2..6")

    # 4b. Positivity proof ingredients under (C), exact integers
    for b in range(2, 60):
        if b >= 3:
            assert b*(b+7)*(b*b-7) > 2*(b*b-1)
            plower = comb(b+1, 3) - b
            assert plower >= 1
            Qmin = b*(b+7)//2  # d=1
            assert plower * Qmin > comb(b+1, 3)
        else:
            assert 7*1 + 2 >= 9  # Q_min for b=2, d=1
            assert -1 + 1*(7*1 + 2) > 0
    print("  positivity W>0 under (C): pigeonhole + b=2, b>=3 inequalities OK")

    # 5. W0 >= B_q(n) for the universal family (checked range)
    def Bq(q, n):
        return min((q-k)*(n*n - comb(n+k-1, k)) for k in range(1, q+1))
    for d in range(2, 8):
        q = 3*d + 1
        for b in range(2, 25):
            assert -comb(b+1, 3) >= Bq(q, b+1)
    print("  W0=-C(b+1,3) >= B_{3d+1}(b+1) checked for d=2..7, b=2..24: OK")

    # 6. Cell-free type-window checks on the family: identify decomposable
    #    Apéry elements and their minimal length/level for a sample.
    #    (Direct arithmetic check of the level windows for types (u,v).)
    def window(u, v, d, q):
        r = u + v
        S = u + d*v
        c1 = 1 - v
        lo = max(r, S + min(0, c1), 2)
        hi = min(q, S + r - 1)
        return lo, hi
    # Type (0,2) and (0,3) in the construction must contain levels 2d+1 and q
    for d in (2, 3, 4):
        lo2, hi2 = window(0, 2, d, 3*d+1)
        lo3, hi3 = window(0, 3, d, 3*d+1)
        assert lo2 <= 2*d+1 <= hi2 and lo3 <= 3*d+1 <= hi3
    print("  type windows: (0,2) covers 2d+1, (0,3) covers q=3d+1: OK")
    print("ALL EXACT CHECKS PASSED")

if __name__ == '__main__':
    main()

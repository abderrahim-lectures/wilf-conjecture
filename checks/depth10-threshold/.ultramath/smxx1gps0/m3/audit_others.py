#!/usr/bin/env python3
"""Independent exact audit of other members' witnesses (m6 family, m7 single-level,
m1 literature counterexample).  Uses only integers; fast Apéry via Dijkstra and
multiset sums of the single-level generator block."""
import sys, os, heapq
from math import comb
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core import Phi_q, B_q, Lp_of

def apery_dijkstra(m, gens, c):
    """Apéry set of S = <gens> U [c,inf), gens[0]=m; returns w[0..m-1]."""
    INF = 10**60
    w = [INF] * m
    w[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d != w[r]:
            continue
        for g in gens:
            nr = (r + g) % m
            nd = d + g
            if nd < w[nr]:
                w[nr] = nd
                heapq.heappush(pq, (nd, nr))
    for r in range(m):
        cand = c + ((r - c) % m)
        if cand < w[r]:
            w[r] = cand
    return w

def multiset_sums_bounded(B, q):
    """All sums of multisets of B of size 0..q-1 mapped to minimal size."""
    best = {}
    def rec(i, left, s, sz):
        if left == 0:
            if s not in best or sz < best[s]:
                best[s] = sz
            return
        if i == len(B):
            return
        # choose k copies of B[i]
        for k in range(left + 1):
            rec(i + 1, left - k, s + k * B[i], sz + k)
    for r in range(0, q):
        rec(0, r, 0, 0)
    return best

def verify_single_level(q, u, m, rho, deltas, label=''):
    """Profile p=(1,0^{u-2},b,...), B_i=u*m-rho+delta_i, S=<m,B>U[c,inf)."""
    b = len(deltas)
    c = q * m - rho
    B = [u * m - rho + d for d in deltas]
    assert len(set(B)) == b
    for x in B:
        assert (x + rho) // m == u, (x, (x + rho) // m, u)
    w = apery_dijkstra(m, [m] + B, c)
    # conductor check: c-1 not in S, all >= c in S by construction
    assert w[(c - 1) % m] > c - 1, ('c-1 in S', c)
    assert max(w) == c + m - 1
    sums = multiset_sums_bounded(B, q + 1)
    # Apéry elements: w[r] for r=1..m-1; determine minimal B-length
    # (0 is represented by empty multiset)
    inv_w = {v: r for r, v in enumerate(w) if r > 0}
    dec_by_level = {}
    prim_elems = []
    n_prim_L = 0
    pq = 0
    pj = [0] * (q - 1)
    for x, r in sums.items():
        if x == 0:
            continue
        if x in inv_w:  # x is an Apéry element
            lvl = (x + rho) // m
            if r == 1:
                prim_elems.append(x)
                if x < c:
                    n_prim_L += 1
                    pj[lvl - 1] += 1
            else:
                if 2 <= lvl <= q:
                    dec_by_level[lvl] = dec_by_level.get(lvl, 0) + 1
    # m is primitive at level 1
    pj[0] += 1
    n_prim_L += 1
    # p_q = number of primitives >= c (Apéry elements not hit by any sum <=q-1?)
    # Count primitives in X_q: Apéry elements >= c not decomposable.
    # All Apéry elements with minimal B-length 1 are in prim_elems if they are sums.
    # Any Apéry element >= c not in inv_w sums? inv_w covers all w[r], but sums only <=q-1;
    # for single-level, Apéry elements are either B-multiset sums of size <=q-1 or fill >=c
    # not represented; those fill elements are primitive unless representable.
    # Compute p_q directly: Apéry elements >=c not in dec set and not in prim_elems.
    Ap = set(w[1:])
    dec_vals = set()
    for x, r in sums.items():
        if x in Ap and r >= 2 and x < c + m:
            dec_vals.add(x)
    prim_vals = {x for x in Ap if x not in dec_vals}
    pq = sum(1 for x in prim_vals if x >= c)
    # profile check
    p = tuple(pj)
    expected = tuple((1,) + (0,) * (u - 2) + (b,) + (0,) * (q - 1 - u))
    assert p == expected, (label, p, expected)
    # L via genus
    genus = sum((w[r] - r) // m for r in range(1, m))
    L = c - genus
    W0 = n_prim_L * L - q * (m - pq) + rho
    W0r = W0 - rho
    Lp = Lp_of(p)
    # identity from b_j = dec_by_level (should equal b_j)
    ident = n_prim_L * (n_prim_L - 1) * (q - 1) - n_prim_L * Lp
    for j, cnt in dec_by_level.items():
        ident += (n_prim_L * (q - j) - q) * cnt
    assert ident == W0r, (label, ident, W0r)
    print(f'{label}: q={q} u={u} n={n_prim_L} m={m} rho={rho} profile={p} '
          f'Lp={Lp} W0-rho={W0r} dec={dict(sorted(dec_by_level.items()))} '
          f'Phi_q(n)-n(n-1)={Phi_q(n_prim_L,q)-n_prim_L*(n_prim_L-1)}')
    return W0r, p

def main():
    # 1. m6 support-{1,2} family (level 2), q=10,11,12
    print('=== m6 support-{1,2} family (audit) ===')
    from math import gcd
    def choose_params(q, n):
        eps = 2; base = q + 1; delta = 2 * q - 1
        while delta <= 2 * q - 3 or gcd(delta, eps) != 1:
            delta += 2
        deltas = [delta * (base ** i) for i in range(n - 1)]
        dmax = deltas[-1]
        lb = max((q - 2) * eps + (q - 1) * dmax + 2,
                 (q - 1) * (eps + dmax) + 3)
        m = lb + ((1 - lb) % delta)
        if m <= lb: m += delta
        return eps, deltas, m
    for q in (10, 11, 12):
        for n in (2, 3, 4, 5):
            eps, deltas, m = choose_params(q, n)
            # their c=(q-1)m+eps -> rho=m-eps
            W0r, p = verify_single_level(q, 2, m, m - eps, deltas,
                                         label=f'm6 q={q} n={n}')
            assert W0r == Phi_q(n, q) - n * (n - 1)
    # 2. m7 witnesses
    print('\n=== m7 single-level witnesses (audit) ===')
    m7 = [
        (10, 2, 1963, 49, [33, 60, 107], -216),
        (11, 2, 50000, 1404, [9051, 9082, 9408, 9429], -1075),
        (13, 2, 737, 39, [92, 93], -90),
        (11, 2, 111, 91, [], None),  # placeholder skipped
    ]
    for (q, u, m, a, ds, expect) in m7:
        if not ds: continue
        W0r, p = verify_single_level(q, u, m, m - a, ds, label=f'm7 q={q}')
        if expect is not None:
            assert W0r == expect, (W0r, expect)
    # 3. m1 q=4 counterexample
    print('\n=== m1 q=4 Eliahou-Fromentin counterexample (audit) ===')
    from core import inv_from_gens
    inv = inv_from_gens([10, 12, 13, 41], 32)
    print('  S=<10,12,13,41>_32:', inv)
    assert inv['q'] == 4 and inv['rho'] == 8 and inv['n'] == 3 and inv['W0r'] == -3
    assert inv['p'] == (1, 2, 0)
    print('ALL OTHER-MEMBER WITNESS AUDITS PASSED')

if __name__ == '__main__':
    main()

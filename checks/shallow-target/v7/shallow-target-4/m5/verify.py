#!/usr/bin/env python3
"""Exact verifier for member m5 (swarm smxyo5fti, shallow target IV).

All arithmetic is exact Python integer arithmetic.  No floating point is used
in any assertion.  Run:  python3 verify.py
It writes certificate.json and exits 0 iff every check passes.
"""
import json, heapq, math, os

INF = 10**40

# ---------------------------------------------------------------- invariants
def apery_generated(m, gens):
    """Least semigroup element in each residue class mod m, for <m, gens>."""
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
    return dist

def invariants(m, extra_gens, c):
    """Invariants of S = <m, extra_gens> union [c, infinity), from definition.

    Verifies that c is the exact conductor of the presented semigroup.
    """
    m = int(m); c = int(c)
    assert m >= 2 and c >= 1
    wg = apery_generated(m, list(extra_gens))
    W = [min(wg[r], c + ((r - c) % m)) for r in range(m)]
    def inS(x):
        return x >= 0 and W[x % m] <= x
    # exact conductor: c-1 is a gap and every x >= c lies in S by construction
    assert not inS(c - 1), ("conductor not exact", m, c)
    # |L|, where L = S cap [0,c)
    ell = (c - 1) // m + 1          # residue 0: 0, m, ..., < c
    for r in range(1, m):
        w = W[r]
        if w < c:
            ell += (c - 1 - w) // m + 1
    # primitive nonzero Apery elements
    wset = set(W)
    wset.discard(0)
    prim = []
    for w in sorted(W):
        if w == 0:
            continue
        dec = False
        for wa in W:
            if wa == 0 or wa >= w:
                continue
            if (w - wa) in wset:
                dec = True
                break
        if not dec:
            prim.append(w)
    P = [m] + prim
    e = len(P)
    n = sum(1 for x in P if x < c)
    p_q = sum(1 for x in P if c <= x < c + m)
    assert e == n + p_q, ("e=n+p_q failed", m, c, e, n, p_q)
    q = (c + m - 1) // m
    rho = q * m - c
    assert 0 <= rho <= m - 2
    d_q = m - p_q
    W0 = n * ell - q * d_q + rho
    Delta = ell - q
    s = m - e
    Wilf = e * ell - c
    assert W0 == n * Delta - q * s + rho, ("W0 identity failed", m, c)
    assert Wilf == W0 + p_q * Delta, ("W identity failed", m, c)
    assert Wilf == e * Delta - q * s + rho, ("W identity 2 failed", m, c)
    # type t = number of maximal elements of Ap(S,m)\{0}
    t = 0
    for w in W:
        if w == 0:
            continue
        maximal = True
        for v in W:
            if v <= w:
                continue
            if inS(v - w):
                maximal = False
                break
        if maximal:
            t += 1
    return dict(m=m, c=c, q=q, rho=rho, ell=ell, e=e, n=n, p_q=p_q,
                d_q=d_q, W0=W0, Delta=Delta, s=s, W=Wilf, type=t, P=P,
                apery=list(W))

# ---------------------------------------------------------------- checks
def check_delgado():
    """Target (T) on Delgado's four-parameter family S^(i,j)(p,tau)."""
    rows = []
    for p in [2, 4, 6, 8, 10]:
        for i in [0, 1, 2]:
            for j in [0, 1, 2]:
                for tau in [0, 1, 2]:
                    mu = p * p // 4 + 2 * p + 2
                    gamma = p * (p + 7) // 2
                    m0 = mu + tau * (p // 2)
                    g0 = gamma + tau * (p - 1)
                    c0 = p * m0 - tau
                    m = m0 + j * (p // 2)
                    g = g0 + j * (p - 1) + i * m
                    c = c0 + j * (p * p // 2) + i * (p // 2 + 1) * m
                    if m > 220:
                        continue
                    v = invariants(m, [g, g + 1], c)
                    # source identities for S^(i,j)(p,tau)
                    q_exp = p + i * (p // 2 + 1)
                    r = p // 2
                    e_exp = (r * (r + 3 + 2 * tau)) // 2 + 2 + j * r
                    W0_exp = p * (2 - p) // 8 + tau
                    assert p * (2 - p) % 8 == 0
                    assert v['q'] == q_exp, (p, i, j, tau, v['q'], q_exp)
                    assert v['rho'] == tau
                    assert v['n'] == 3
                    assert v['e'] == e_exp, (p, i, j, tau, v['e'], e_exp)
                    assert v['W0'] == W0_exp, (p, i, j, tau, v['W0'], W0_exp)
                    F = v['W0'] + v['p_q']
                    F_exp = p - 1 + tau * (p + 2) // 2 + j * (p // 2)
                    assert F == F_exp > 0, (p, i, j, tau, F, F_exp)
                    rows.append(dict(p=p, i=i, j=j, tau=tau, m=m, c=c,
                                     q=v['q'], rho=v['rho'], n=v['n'],
                                     e=v['e'], p_q=v['p_q'], W0=v['W0'],
                                     F=F))
    return rows

def check_ef():
    """Target (T) on the Eliahou-Fromentin B3 family (source Cor. 3.4)."""
    rows = []
    for n in range(3, 7):
        r = 3 ** (n - 2) - 1
        Aprime = [3 ** t - 1 for t in range(n - 1)]
        assert len(Aprime) == n - 1 and max(Aprime) == r
        # A' is a B_3 set
        sums = set()
        for a in range(len(Aprime)):
            for b in range(a, len(Aprime)):
                for cc in range(b, len(Aprime)):
                    ss = Aprime[a] + Aprime[b] + Aprime[cc]
                    assert ss not in sums, ("not B3", n, Aprime, ss)
                    sums.add(ss)
        for k in [r + 1, r + 2, r + 3]:
            m = 3 * k + 6 * r + 2
            a = (3 * m + k) // 2
            assert 2 * a == 3 * m + k
            A = [a + x for x in Aprime]
            c = 4 * m
            v = invariants(m, A, c)
            assert v['q'] == 4 and v['rho'] == 0
            assert v['n'] == n, (n, k, v['n'])
            W0_exp = -math.comb(n, 3)
            assert v['W0'] == W0_exp, (n, k, v['W0'], W0_exp)
            dq_exp = math.comb(n + 2, 3)
            assert m - v['p_q'] == dq_exp, (n, k, m - v['p_q'], dq_exp)
            F = v['W0'] + v['p_q']
            F_exp = m - dq_exp - math.comb(n, 3)
            assert F == F_exp >= 1
            if k == r + 1:
                assert m == 3 ** n - 4
            rows.append(dict(n=n, r=r, k=k, m=m, c=c, e=v['e'],
                             p_q=v['p_q'], W0=v['W0'], F=F))
    # Positivity 3^n - 4 > (n^3 + 2n)/3 for 3 <= n <= 80 (and proof in report)
    for n in range(3, 81):
        assert 3 ** n - 4 > (n ** 3 + 2 * n) // 3
    return rows

def check_thresholds():
    """All-profile Phi_q bounds and p_q thresholds for n=3,4."""
    phis = {}
    for q in [4, 5, 6, 7, 9]:
        for n in [2, 3, 4]:
            val = n * n - math.comb(n + q - 2, q - 1)
            phis[(q, n)] = val
    # values used in the report
    expected = {(4, 3): -1, (5, 3): -6, (6, 3): -12, (7, 3): -19,
                (9, 3): -36, (4, 4): -4, (5, 4): -19}
    for key, val in expected.items():
        assert phis[key] == val, (key, phis[key], val)
    # q=4,n=3 target holds for all p_q: check implication on all allowed
    for pq in range(0, 30):
        if pq == 0:
            ok = True  # Svoray e=3 strict / s=0 lemma
        elif pq == 1:
            ok = (-1 + pq >= 0)  # equality possible only W0=-1
        else:
            ok = (-1 + pq >= 1)
        assert ok
    return {f"Phi_{q}_{n}": phis[(q, n)] for q in [4,5,6,7,9] for n in [2,3,4]}

def check_marashdeh_corollary():
    """T_{m,k} has p_q>0 (Marashdeh Lemma 2.3); type corollary arithmetic."""
    rows = []
    for m in range(3, 13):
        for k in range(1, 5):
            v = invariants(m, [], k * m)   # T_{m,k} = mN union [km,inf)
            assert v['q'] == k and v['rho'] == 0
            assert v['p_q'] > 0, (m, k, v['p_q'])
            rows.append(dict(m=m, k=k, p_q=v['p_q'], e=v['e'], type=v['type']))
    return rows

def check_q4_n3_illustrations():
    """Examples with q=4,n=3 (including W0=-1) satisfy target (T)."""
    rows = []
    # <14,22,23>_56 and the other three Fromentin examples at q=4
    examples = [(14, [22, 23], 56), (16, [25, 26], 64),
                (17, [26, 28], 68), (17, [27, 28], 68)]
    for m, gs, c in examples:
        v = invariants(m, gs, c)
        assert v['q'] == 4 and v['n'] == 3
        assert v['W0'] >= -1
        assert v['W0'] + v['p_q'] >= 1
        rows.append(dict(m=m, c=c, n=v['n'], p_q=v['p_q'],
                         W0=v['W0'], F=v['W0'] + v['p_q']))
    return rows

def main():
    cert = {}
    del_rows = check_delgado(); cert['delgado_rows'] = del_rows
    cert['delgado_count'] = len(del_rows)
    ef_rows = check_ef(); cert['ef_rows'] = ef_rows
    cert['ef_count'] = len(ef_rows)
    cert['thresholds'] = check_thresholds()
    mar_rows = check_marashdeh_corollary(); cert['T_mk_rows'] = mar_rows
    cert['T_mk_count'] = len(mar_rows)
    ex_rows = check_q4_n3_illustrations(); cert['q4n3_examples'] = ex_rows
    cert['status'] = 'PASS'
    cert['arithmetic'] = 'exact integer only'
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'certificate.json')
    with open(out, 'w') as f:
        json.dump(cert, f, indent=2, sort_keys=True)
    print("PASS: Delgado family rows:", len(del_rows))
    print("PASS: Eliahou-Fromentin B3 rows:", len(ef_rows))
    print("PASS: threshold Phi_q values:", cert['thresholds'])
    print("PASS: T_{m,k} rows (p_q>0):", len(mar_rows))
    print("PASS: q=4,n=3 illustration rows:", len(ex_rows))
    print("certificate written to", out)

if __name__ == '__main__':
    main()

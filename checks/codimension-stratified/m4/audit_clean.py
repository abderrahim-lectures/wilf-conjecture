#!/usr/bin/env python3
"""Clean-room independent audit of the exact claims in results/structured-d.md.

No import of research/structured-d code.  All arithmetic is Python int or
fractions.Fraction; no floating point is used in any assertion.

Run:  python3 audit_clean.py
Exit 0 iff every check passes; prints AUDIT-CLEAN: ALL CHECKS PASSED.
Writes audit_certificate.json.
"""
import json
import sys
from math import comb, gcd
from fractions import Fraction

# --------------------------------------------------------------------------
# Kunz enumeration and exact invariants (independent implementation)
# --------------------------------------------------------------------------

def is_kunz(k):
    m = len(k)
    if m < 2 or k[0] != 0:
        return False
    for i in range(1, m):
        if k[i] < 1:
            return False
    for i in range(1, m):
        for j in range(1, m):
            s = i + j
            eps = 1 if s >= m else 0
            if k[i] + k[j] + eps < k[s % m]:
                return False
    return True


def gen_kunz(m, qmax):
    """All Kunz vectors of multiplicity m with entries in [1,qmax]."""
    if m < 2 or qmax < 1:
        return
    if m == 2:
        for v in range(1, qmax + 1):
            yield (0, v)
        return
    k = [0] * m

    def rec(i):
        if i == m:
            yield tuple(k)
            return
        for v in range(1, qmax + 1):
            k[i] = v
            ok = True
            # check every Kunz inequality whose right-hand side is assigned
            for a in range(1, i + 1):
                for b in range(1, i + 1):
                    s = a + b
                    eps = 1 if s >= m else 0
                    rhs = s % m
                    if rhs <= i and k[a] + k[b] + eps < k[rhs]:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                yield from rec(i + 1)
        k[i] = 0

    yield from rec(1)


def analyse(k):
    """Exact invariants of the numerical semigroup given by Kunz vector k."""
    assert is_kunz(k), ("invalid Kunz vector", k)
    m = len(k)
    X = [i + m * k[i] for i in range(m)]
    Xset = set(X)
    assert len(Xset) == m
    # decomposable Apéry elements: x_i = x_a + x_b with a,b nonzero
    dec = set()
    for i in range(1, m):
        xi = X[i]
        for a in range(1, m):
            b = (i - a) % m
            if b == 0:
                continue
            if X[a] + X[b] == xi:
                dec.add(i)
                break
    maxX = max(X)
    c = maxX - m + 1
    q = (c + m - 1) // m
    rho = q * m - c
    assert 0 <= rho < m
    assert q == max(k), (k, q, max(k))
    P = sorted([m] + [X[i] for i in range(1, m) if i not in dec])
    e = len(P)
    assert e + len(dec) == m, (k, e, len(dec))
    Pset = set(P)
    n = sum(1 for p in P if p < c)
    pq = sum(1 for p in P if c <= p < c + m)
    assert pq == e - n
    D = m - e
    assert D == len(dec)
    lev = [(x + rho) // m for x in X]
    for i in range(m):
        # level is either the Kunz order k_i or k_i+1 (depending on i+rho >= m)
        assert lev[i] == k[i] or lev[i] == k[i] + 1, (k, i, lev[i], k[i])
    Lsize = sum(max(0, q - lev[i]) for i in range(m))
    Lp = 0
    p = [0] * (q + 1)
    for i in range(1, m):
        if i not in dec:
            if X[i] < c:
                p[lev[i]] += 1
                Lp += lev[i] - 1
    if m < c:
        p[1] += 1  # m itself
    assert sum(p) == n
    b = [0] * (q + 1)
    for i in dec:
        j = lev[i]
        assert 2 <= j <= q
        b[j] += 1
    assert sum(b) == D
    J = sum(j * b[j] for j in range(2, q + 1))
    E = q * D - J
    dq = m - pq
    W0 = n * Lsize - q * dq + rho
    W = e * Lsize - c
    F = W0 - rho + n * Lp
    tau = Lsize - q
    # minimal B-length of decomposable Apéry elements
    B = sorted(p for p in P if p < c and p != m)
    INF = 10 ** 9
    dp = [INF] * (maxX + 1)
    dp[0] = 0
    for v in range(1, maxX + 1):
        best = INF
        for bb in B:
            if bb <= v and dp[v - bb] + 1 < best:
                best = dp[v - bb] + 1
        dp[v] = best
    beta = {}
    for i in sorted(dec):
        r = dp[X[i]]
        assert 2 <= r < INF, (k, X[i], r)
        j = lev[i]
        beta[(j, r)] = beta.get((j, r), 0) + 1
    # type: number of maximal nonzero Apéry elements under <=_S
    t = 0
    for i in range(1, m):
        xi = X[i]
        maximal = True
        for jj in range(1, m):
            if jj == i:
                continue
            y = X[jj]
            diff = y - xi
            if diff >= 0 and diff >= X[diff % m]:
                maximal = False
                break
        if maximal:
            t += 1
    return dict(k=k, m=m, X=X, c=c, q=q, rho=rho, P=P, e=e, n=n, pq=pq,
                D=D, J=J, E=E, b=b, p=p, Lp=Lp, Lsize=Lsize, tau=tau,
                W0=W0, W=W, F=F, beta=beta, t=t, dec=sorted(dec))


# --------------------------------------------------------------------------
# Band / envelope definitions (from results/proof-patterns.md, homology-resolutions-3.md)
# --------------------------------------------------------------------------

def Bqk(n, q, k):
    return (q - k) * (n * n - comb(n + k - 1, k))


def Bq(n, q):
    return min(Bqk(n, q, k) for k in range(1, q + 1))


def Fk_band(k, n, q):
    if k <= (q + 1) // 2:
        return comb(n + k - 1, k) * (n * (q + 1 - 2 * k) + 2 * k - q) - n
    a = q + 1 - k
    return a * comb(n + a - 1, a) + (k - q) * comb(n + k - 1, k) - n


def Lq(n, q):
    return min(Fk_band(k, n, q) for k in range(1, q + 1))


def Dk(n, k):
    return comb(n + k - 1, k) - n


def F_band(n, q, D):
    if n == 1:
        return Fraction(0)
    assert 0 <= D <= Dk(n, q), (n, q, D, Dk(n, q))
    k = 1
    while k < q and Dk(n, k + 1) < D:
        k += 1
    if k == q:
        return Fraction(Bqk(n, q, q))
    den = comb(n + k - 1, k + 1)  # B_{k+1}
    theta = Fraction(D - Dk(n, k), den)
    return (1 - theta) * Bqk(n, q, k) + theta * Bqk(n, q, k + 1)


def f_n2(q, D):
    R = D + 1
    return 2 * ((q + R - 1) // R) - D - 3 + gcd(q, R)


# --------------------------------------------------------------------------
# Checks on one analysed semigroup
# --------------------------------------------------------------------------

def check_semigroup(r):
    q, n, D, J, E, Lp, Lsize, tau = (r['q'], r['n'], r['D'], r['J'], r['E'],
                                     r['Lp'], r['Lsize'], r['tau'])
    W, W0, F, e, m, c, rho, pq, b, p = (r['W'], r['W0'], r['F'], r['e'], r['m'],
                                        r['c'], r['rho'], r['pq'], r['b'], r['p'])
    assert W == e * Lsize - c
    assert W == W0 + pq * tau
    assert W0 == n * tau - q * D + rho
    assert W == e * tau - q * D + rho
    # exact identities
    assert F == W0 - rho + n * Lp
    assert F == n * (n - 1) * (q - 1) + q * (n - 1) * D - n * J
    assert F == n * (n - 1) * (q - 1) - q * D + n * E
    assert E == q * D - J >= 0
    assert Lsize == 1 + (q - 1) * n - Lp + E, (r['k'], Lsize, 1 + (q - 1) * n - Lp + E)
    assert tau == (q - 1) * (n - 1) - Lp + E
    assert Lp == sum((j - 1) * p[j] for j in range(1, q))
    assert Lp <= (q - 2) * (n - 1)
    assert m - pq == n + D
    if q >= 2:
        assert Lsize >= q  # tau >= 0
    if q >= 4:
        # band polytope bound
        assert D <= Dk(n, q), (r['k'], D, Dk(n, q))
        fb = F_band(n, q, D)
        assert Fraction(F) >= fb, (r['k'], F, fb)
        assert fb >= Bq(n, q), (n, q, D, fb, Bq(n, q))
        # corollary 3.14
        assert W >= W0 >= n * (n - 1) - q * D, (r['k'], W, W0, n * (n - 1) - q * D)
        # m8 Lemma A / Theorems
        if n >= 2 and D >= 1:
            R = 2
            while comb(n + R - 1, R) - n < D:
                R += 1
            s = (q - 2) * (n - 1) - Lp
            Ssh = q * D - J
            assert s == sum((q - 1 - ((pp + rho) // m)) for pp in r['P']
                            if pp < c and pp != m)
            assert s >= q - 2 - (q - 1) // R, (r['k'], s, q, R)
            assert tau >= n + q - 3 - (q - 1) // R, (r['k'], tau, n, q, R)
            assert W >= n * (n + q - 3 - (q - 1) // R) - q * D + rho
            if D >= 2:
                assert s + Ssh >= q - 3, (r['k'], s, Ssh, q)
                assert W >= n * (n + q - 4) - q * D + rho
        # m4 level-shadow / chain / type bounds
        alpha = [0] * (q + 1)
        alpha[0] = 1
        if q >= 2:
            alpha[1] = p[1] - 1
        for i in range(2, q):
            alpha[i] = p[i] + b[i]
        for j in range(2, q + 1):
            A = sum(alpha[i] for i in range(0, j))
            assert b[j] <= comb(A + 1, 2), (r['k'], j, b[j], A)
        y = D - b[q]
        assert y <= E
        # y_*(n,D): least y with C(n+y,2) >= D
        ystar = 0
        while comb(n + ystar, 2) < D:
            ystar += 1
        assert E >= ystar, (r['k'], E, ystar)
        # R_*(n,D): max R>=2 with M_R = C(n+R-1,R)-n < D
        Rstar = 2
        while comb(n + Rstar + 1 - 1, Rstar + 1) - n < D:
            Rstar += 1
        # definition: R_*(n,D)=max{R>=2: M_R(n)<D}; if none? D>=1, M_2=C(n+1,2)-n=C(n,2)
        # find largest R with comb(n+R-1,R)-n < D
        Rr = 1
        for RR in range(2, q + 2):
            if comb(n + RR - 1, RR) - n < D:
                Rr = RR
            else:
                break
        assert E >= comb(Rr, 2), (r['k'], E, Rr)
        assert E >= D + pq - r['t'], (r['k'], E, D, pq, r['t'])
    if q == 2:
        # m1 q=2 boundary theory
        assert D == b[2]
        assert J == 2 * D
        assert F == n * (n - 1) - 2 * D
        assert W0 == rho + F
        assert W >= rho
    if q == 3:
        # m1 q=3 boundary theory
        xb = r['beta'].get((2, 2), 0)
        assert F == 2 * n * (n - 1) - 3 * D + n * xb, (r['k'], F, xb)
        assert D == xb + r['beta'].get((3, 2), 0) + r['beta'].get((3, 3), 0)
    if n == 2 and D >= 1:
        assert D <= q - 1
        assert F >= f_n2(q, D), (r['k'], q, D, F, f_n2(q, D))
    return True


# --------------------------------------------------------------------------
# Independent dual certificate checker for the band LP
# --------------------------------------------------------------------------

def check_dual_certificates(qmax=12, nmax=6, Dmax=200):
    checked = 0
    for q in range(4, qmax + 1):
        for n in range(2, nmax + 1):
            # a_s / B_s for s=2..q
            Bs = {s: comb(n + s - 2, s) for s in range(2, q + 1)}
            ms = {s: Fraction(n * s, n - 1) - q - Fraction(n * n, Bs[s])
                 for s in range(2, q + 1)}
            # strict increasing check
            for s in range(2, q):
                assert ms[s] < ms[s + 1]
            Dq = Dk(n, q)
            Dlist = list(range(0, min(Dmax, Dq) + 1)) + [Dq]
            for D in sorted(set(Dlist)):
                if D > Dq:
                    continue
                # k with D_k <= D <= D_{k+1}; k=1..q-1, or k=q at D=Dq
                if D == Dq:
                    k = q - 1
                    theta = Fraction(1)
                else:
                    k = 1
                    while k < q - 1 and Dk(n, k + 1) < D:
                        k += 1
                    theta = Fraction(D - Dk(n, k), Bs[k + 1])
                # primal rho_s = 1 for s<=k, theta at k+1, 0 after
                rho = {s: (Fraction(1) if s <= k else (theta if s == k + 1 else Fraction(0)))
                       for s in range(2, q + 1)}
                # primal objective sum a_s rho_s where a_s = B_s m_s
                primal = sum(Bs[s] * ms[s] * rho[s] for s in range(2, q + 1))
                # dual multipliers from the record:
                # lam = -m_{k+1}; nu = sum_{2..k} B_j (m_{k+1}-m_j);
                # mu_s = sum_{j=s+1..k} B_j (m_{k+1}-m_j) for 2<=s<k; 0 for s>=k
                lam = -ms[k + 1]
                nu = sum(Bs[j] * (ms[k + 1] - ms[j]) for j in range(2, k + 1))
                mu = {}
                for s in range(2, q + 1):
                    if 2 <= s < k:
                        mu[s] = sum(Bs[j] * (ms[k + 1] - ms[j]) for j in range(s + 1, k + 1))
                    else:
                        mu[s] = Fraction(0)
                # verify dual feasibility by direct coefficient check
                # (a_s + lam B_s) - mu_s + mu_{s-1} + [s=2] nu >= 0
                for s in range(2, q + 1):
                    coeff = Bs[s] * ms[s] + lam * Bs[s]
                    if s == 2:
                        coeff += nu
                    coeff -= mu[s]
                    if s >= 3:
                        coeff += mu[s - 1]
                    assert coeff >= 0, (q, n, D, k, s, coeff)
                assert nu >= 0 and all(mu[s] >= 0 for s in range(2, q))
                # primal feasible check
                assert sum(Bs[s] * rho[s] for s in range(2, q + 1)) == D
                for s in range(2, q):
                    assert rho[s + 1] <= rho[s]
                assert rho[2] <= 1 and min(rho.values()) >= 0
                # dual objective = -lam*D - nu
                dual_obj = -lam * D - nu
                assert primal == dual_obj, (q, n, D, k, primal, dual_obj)
                # check equals F_band - n(n-1)(q-1)
                fb = F_band(n, q, D)
                assert primal == fb - n * (n - 1) * (q - 1), (q, n, D, primal, fb)
                checked += 1
    return checked


# --------------------------------------------------------------------------
# Explicit families / witnesses from the record
# --------------------------------------------------------------------------

def check_n2_family():
    full = 0
    for q in range(4, 13):
        for R in range(2, q + 1):
            if R == q:
                m, u, rho = R + 2, R + 3, 0
            else:
                M = R + 3
                m, u, rho = R * M, M * q - 1, R * M - 2
            c = q * m - rho
            levels = [(r * u + rho) // m for r in range(1, R + 1)]
            tgt = [(r * q + R - 1) // R for r in range(2, R + 1)]
            assert levels[1:] == tgt
            res = [(r * u) % m for r in range(1, R + 1)]
            assert 0 not in res and len(set(res)) == R
            assert (c + m - 1) % m not in res
            assert R * u >= c
            used = set(res) | {0}
            X = [0] + [r * u for r in range(1, R + 1)]
            for s in range(m):
                if s not in used:
                    X.append(c + ((s - c) % m))
            # From X construct k and analyse
            assert len(X) == m and len(set(X)) == m
            assert set(x % m for x in X) == set(range(m))
            wmap = {x % m: x for x in X}
            for x in X:
                for y in X:
                    assert x + y >= wmap[(x + y) % m]
            k = tuple((wmap[i] - i) // m for i in range(m))
            assert k[0] == 0
            r = analyse(k)
            assert r['q'] == q and r['n'] == 2 and r['D'] == R - 1
            assert r['J'] == sum(tgt)
            assert r['F'] == f_n2(q, R - 1)
            full += 1
    wide = 0
    for q in range(4, 61):
        for R in range(2, q + 1):
            if R == q:
                m, u, rho = R + 2, R + 3, 0
            else:
                M = R + 3
                m, u, rho = R * M, M * q - 1, R * M - 2
            c = q * m - rho
            tgt = [(r * q + R - 1) // R for r in range(2, R + 1)]
            levels = [((r * u + rho) // m) for r in range(2, R + 1)]
            assert levels == tgt
            res = [(r * u) % m for r in range(1, R + 1)]
            assert 0 not in res and len(set(res)) == R
            assert (c + m - 1) % m not in res
            assert R * u >= c and u >= m + 1 and u < c
            wide += 1
    return full, wide


def check_small_D_families():
    """D=1,2,3 sharp families from Theorem 3.3 / coordinator verifier."""
    checked = 0
    for q in range(4, 41):
        for n in range(2, 10):
            for D in (1, 2, 3):
                if D >= 2 and n == 2:
                    continue
                if D == 1:
                    if q % 2 == 0:
                        a = q // 2
                        m = n + 1
                        k = (0,) + (a,) * (m - 2) + (2 * a,)
                    else:
                        a = (q - 1) // 2
                        if n == 2:
                            k = (0, q, a)
                        else:
                            m = n + 1
                            s = (m - 2) // 2
                            k = (0,) + (a,) * s + (a + 1,) * (m - 2 - s) + (2 * a + 1,)
                elif D == 2:
                    if q % 2 == 0:
                        a = q // 2
                        k = (0,) + (a,) * (n - 1) + (q,) * 2
                    else:
                        a = q // 2
                        if n == 3:
                            k = (0, a + 1, a, q, q - 1)
                        else:
                            k = (0,) + (a + 1,) * (n - 2) + (a,) + (q,) * 2
                else:
                    if q % 2 == 0:
                        a = q // 2
                        if n == 3:
                            k = (0, a, q, a, q, q, q)
                        else:
                            k = (0,) + (a,) * (n - 1) + (q,) * 3
                    else:
                        a = q // 2
                        if n == 3:
                            k = (0, q, a, a, q - 1, q - 1, q - 1)
                        elif n == 4:
                            k = (0,) + (a + 1,) * (n - 2) + (a,) + (q,) * 2 + (q - 1,)
                        else:
                            k = (0,) + (a + 1,) * (n - 2) + (a,) + (q,) * 3
                assert is_kunz(k)
                r = analyse(k)
                assert r['q'] == q and r['n'] == n and r['D'] == D
                assert r['J'] == q * D
                assert r['F'] == n * (n - 1) * (q - 1) - q * D
                checked += 1
    return checked


def check_closed_forms_and_near_attainment():
    # closed forms against definitions
    for q in range(4, 301):
        assert Bq(2, q) == -((q - 3) ** 2 // 4), (q, Bq(2, q))
        assert Lq(2, q) == -((q - 2) ** 2 // 8), (q, Lq(2, q))
    hits = {name: [] for name in ('B', 'B+1', 'L', 'L+1')}
    for q in range(4, 121):
        B2 = Bq(2, q)
        L2 = Lq(2, q)
        for D in range(1, q):
            f = f_n2(q, D)
            if f == B2:
                hits['B'].append((q, D))
            if f == B2 + 1:
                hits['B+1'].append((q, D))
            if f == L2:
                hits['L'].append((q, D))
            if f == L2 + 1:
                hits['L+1'].append((q, D))
    assert set(hits['B']) == {(4, 2), (4, 3), (5, 3), (6, 4)}
    assert set(hits['B+1']) == {(5, 2), (5, 4), (7, 5)}
    assert set(hits['L']) == {(4, 2), (4, 3), (5, 3), (6, 4), (7, 5), (8, 6)}
    assert set(hits['L+1']) == {(5, 2), (5, 4), (7, 4), (9, 7)}
    return hits


def check_explicit_witnesses():
    # m4 refutation witness: q=4,m=60,rho=51,n=8,D=25,b_q=25,E=0
    # reconstruct from report B={95,97,101,103,106,116,119}, p_q=27
    # We instead verify the listed Kunz vector if provided in report; search for a
    # witness with these invariants in the m=60 box is impossible; use the report's
    # explicit X if derivable.  Report gives X via B and p_q; skip exact X
    # reconstruction, but check the listed S_k family and n=2 equality witness.
    # S_k = <5k,...,5k+4>; use Apéry set computed by shortest paths.
    checked = 0
    for k in range(3, 31):
        gens = [5 * k + i for i in range(5)]
        m = gens[0]
        # Dijkstra for Apéry set mod m
        INF = 10 ** 18
        dist = [INF] * m
        dist[0] = 0
        import heapq
        pq = [(0, 0)]
        while pq:
            d, u = heapq.heappop(pq)
            if d != dist[u]:
                continue
            for g in gens[1:]:
                v = (u + g) % m
                nd = d + g
                if nd < dist[v]:
                    dist[v] = nd
                    heapq.heappush(pq, (nd, v))
        assert all(d < INF for d in dist)
        kk = tuple((dist[i] - i) // m for i in range(m))
        assert kk[0] == 0 and all(kk[i] >= 1 for i in range(1, m))
        assert is_kunz(kk)
        r = analyse(kk)
        q = (5 * k + 2) // 4  # ceil((5k-1)/4)
        assert r['m'] == 5 * k and r['n'] == 5 and r['e'] == 5
        # report: q=ceil((5k-1)/4), rho=0, D=5k-5, Lp=0, |L|=q(2q-1), tau=2q(q-1)
        assert r['c'] == 5 * k * q, (k, r['c'], 5 * k * q)
        assert r['q'] == q
        assert r['rho'] == 0
        assert r['D'] == 5 * k - 5
        assert r['Lp'] == 0
        assert r['Lsize'] == r['q'] * (2 * r['q'] - 1)
        assert r['tau'] == 2 * r['q'] * (r['q'] - 1)
        assert r['F'] == r['W'] == 5 * r['q'] * (2 * r['q'] - 1 - k)
        checked += 1
    # two-generated n=2 witness equality <5,6>, <5,7>
    for (a, b, qq) in [(5, 6, 4), (5, 7, 5)]:
        # Apéry wrt m=5 generated by 5,6 or 5,7
        m = a
        gens = [a, b]
        INF = 10 ** 18
        dist = [INF] * m
        dist[0] = 0
        import heapq
        pq = [(0, 0)]
        while pq:
            dd, u = heapq.heappop(pq)
            if dd != dist[u]:
                continue
            for g in gens[1:]:
                v = (u + g) % m
                nd = dd + g
                if nd < dist[v]:
                    dist[v] = nd
                    heapq.heappush(pq, (nd, v))
        kk = tuple((dist[i] - i) // m for i in range(m))
        r = analyse(kk)
        assert r['q'] == qq and r['n'] == 2 and r['D'] == 3
        checked += 1
    return checked



# --------------------------------------------------------------------------
# Explicit witnesses from m4, m8, and audit errata
# --------------------------------------------------------------------------

def reconstruct_E0(q, m, rho, B):
    """Reconstruct the E=0 Apéry set from (q,m,rho,B) and analyze it."""
    c = q * m - rho
    B = sorted(B)
    res = [0] + [b % m for b in B]
    assert len(set(res)) == len(res), (q, m, rho, B)
    resset = set(res)
    X = [0] + B + [c + ((r - c) % m) for r in range(m) if r not in resset]
    assert len(X) == m and len(set(X)) == m
    assert set(x % m for x in X) == set(range(m))
    wmap = {x % m: x for x in X}
    for x in X:
        for y in X:
            assert x + y >= wmap[(x + y) % m]
    k = tuple((wmap[i] - i) // m for i in range(m))
    assert is_kunz(k)
    return analyse(k)


def check_m4_witnesses():
    # Section 6.1: q=4, m=60, rho=51, B=...
    r = reconstruct_E0(4, 60, 51, [95, 97, 101, 103, 106, 116, 119])
    P_rep = [60, 95, 97, 101, 103, 106, 116, 119, 189, 191, 193, 195, 197, 199,
             205, 208, 210, 218, 224, 227, 228, 229, 230, 231, 233, 234, 237,
             241, 242, 243, 244, 245, 246, 247, 248]
    assert r['P'] == P_rep, (r['P'], P_rep)
    assert r['q'] == 4 and r['m'] == 60 and r['c'] == 189 and r['rho'] == 51
    assert r['n'] == 8 and r['D'] == 25 and r['b'][4] == 25
    assert r['J'] == 100 and r['E'] == 0 and r['pq'] == 27
    assert r['t'] == 52 and r['F'] == 68
    assert r['b'][4] > 2 * r['n'] - 3
    # Section 6.2 sharpness table E=0, D=C(n,2), q=4
    table = [
        (3, 21, 7, [39, 41]),
        (4, 31, 18, [53, 58, 59]),
        (5, 37, 22, [63, 64, 67, 72]),
        (6, 67, 49, [110, 118, 127, 129, 133]),
        (7, 61, 55, [97, 100, 101, 109, 115, 120]),
    ]
    for (n, m, rho, B) in table:
        rr = reconstruct_E0(4, m, rho, B)
        assert rr['q'] == 4 and rr['n'] == n and rr['D'] == n * (n - 1) // 2
        assert rr['E'] == 0
    return len(table) + 1


def check_m4_chain_table():
    rows = [
        (4, 1, 3, (0, 2, 4)),
        (4, 2, 5, (0, 3, 4, 1, 4)),
        (4, 3, 5, (0, 1, 2, 3, 4)),
        (5, 1, 3, (0, 5, 2)),
        (5, 2, 4, (0, 5, 3, 1)),
        (5, 3, 5, (0, 4, 1, 5, 2)),
        (5, 4, 6, (0, 1, 2, 3, 4, 5)),
        (6, 4, 7, (0, 5, 1, 6, 2, 5, 3)),
        (6, 5, 7, (0, 1, 2, 3, 4, 5, 6)),
        (7, 5, 9, (0, 6, 1, 7, 2, 6, 3, 6, 4)),
        (7, 6, 8, (0, 1, 2, 3, 4, 5, 6, 7)),
        (8, 7, 9, (0, 1, 2, 3, 4, 5, 6, 7, 8)),
    ]
    for (q, D, m, k) in rows:
        assert len(k) == m and is_kunz(k)
        r = analyse(k)
        assert r['q'] == q and r['D'] == D and r['n'] == 2
        assert r['E'] == D * (D - 1) // 2, (q, D, r['E'])
    return len(rows)


def check_m4_small_table():
    # (n, D) -> (y_*, R_* or None, max)
    rows = [
        (2, 2, 1, 2, 1), (2, 3, 1, 3, 3), (2, 4, 2, 4, 6),
        (3, 4, 1, 2, 1), (3, 7, 2, 2, 2),
        (4, 6, 0, None, 0), (4, 7, 1, 2, 1), (4, 8, 1, 2, 1),
        (5, 6, 0, None, 0), (6, 8, 0, None, 0),
    ]
    for (n, D, ystar, Rstar, mx) in rows:
        y = 0
        while comb(n + y, 2) < D:
            y += 1
        assert y == ystar
        Rr = None
        for RR in range(2, n + 3):
            if comb(n + RR - 1, RR) - n < D:
                Rr = RR
        assert Rr == Rstar, (n, D, Rr, Rstar)
        mval = max(ystar, 0 if Rstar is None else comb(Rstar, 2))
        assert mval == mx
    return len(rows)


def check_m8_band_witnesses():
    """Exact Fraction monotone-band witnesses with F<0 at S_k parameters."""
    from fractions import Fraction

    def lambda_E(q, n, kk):
        lam = {}
        for r in range(2, q + 1):
            Wr = q + 1 - r
            for w in range(1, Wr + 1):
                tr = kk + 1 - r if r <= kk else 0
                lam[(r, w)] = Fraction(1 if w > Wr - tr else 0)
        return lam

    def check_lambda(q, n, lam):
        for r in range(2, q + 1):
            Wr = q + 1 - r
            for w in range(1, Wr + 1):
                v = lam[(r, w)]
                assert 0 <= v <= 1
                if w < Wr:
                    assert v <= lam[(r, w + 1)]
                if r >= 3:
                    assert v <= lam[(r - 1, w)]
        D = sum(comb(n + r - 2, r) * lam[(r, q + 1 - r)] for r in range(2, q + 1))
        F = n * (n - 1) * (q - 1) + sum(
            comb(n + r - 2, r) * (-q * lam[(r, q + 1 - r)]
                                  + n * sum(lam[(r, w)] for w in range(1, q - r + 1)))
            for r in range(2, q + 1))
        return D, F

    cnt = 0
    for k in range(6, 31):
        q = (5 * k - 1 + 3) // 4
        n = 5
        D = 5 * k - 5
        M = [0, 0]
        cum = 0
        for r in range(2, q + 1):
            cum += comb(n + r - 2, r)
            M.append(cum)
        R = 2
        while M[R] < D:
            R += 1
        k1 = max(2, R - 1)
        k2 = R
        Mlo, Mhi = M[k1], M[k2]
        assert Mlo < D <= Mhi
        w1 = Fraction(Mhi - D, Mhi - Mlo)
        w2 = 1 - w1
        lam1 = lambda_E(q, n, k1)
        lam2 = lambda_E(q, n, k2)
        lam = {key: w1 * lam1[key] + w2 * lam2[key] for key in lam1}
        Dv, Fv = check_lambda(q, n, lam)
        assert Dv == D and Fv < 0, (k, Dv, D, Fv)
        cnt += 1
    return cnt


def check_errata():
    """Exact verification of two documentation/count discrepancies."""
    # (E1) report/coordinator_theorems claim a_s/B_s = 2s-2-q for n=2;
    # actual a_s/B_s = 2s-4-q (witness s=2).
    q, s = 7, 2
    n = 2
    Bs = comb(n + s - 2, s)
    Hs1 = comb(n + s - 2, s - 1)
    a_s = n * (Hs1 - n) - q * Bs
    assert Bs == 1
    assert a_s == 2 * s - 4 - q == -q
    assert a_s != 2 * s - 2 - q
    # (E2) report says 5,107 dual certificates; distinct triples (q,n,D)
    # in the stated grid (4<=q<=12, 2<=n<=6, D<=200 plus D=D_q) number 5,081;
    # the extra 26 are repeated boundary checks.
    distinct = 0
    repeated = 0
    for q in range(4, 13):
        for n in range(2, 7):
            Dmax = Dk(n, q)
            distinct += min(Dmax, 200) + 1
            if Dmax > 200:
                distinct += 1
            else:
                repeated += 1
    assert distinct == 5081 and repeated == 26
    assert distinct + repeated == 5107
    return {'a_s_actual_n2': '2s-4-q', 'a_s_printed_n2': '2s-2-q',
            'dual_distinct_triples': distinct, 'dual_repeated_boundary': repeated,
            'dual_printed_count': distinct + repeated}



def check_structured(r):
    """m2 structured-class assertions (symmetric, pseudo-symmetric, MED)."""
    q, n, D, m, c, e, Lsize = (r['q'], r['n'], r['D'], r['m'], r['c'],
                                r['e'], r['Lsize'])
    flags = dict(sym=False, psym=False, med=False)
    if D == 0:
        flags['med'] = True
        assert m >= n + 1
        assert r['F'] == n * (n - 1) * (q - 1)
    if q >= 4 and m >= 3:
        levs = [(x + r['rho']) // m for x in r['X']]
        top_count = sum(1 for j in levs if j == q)
        if c % 2 == 0 and 2 * Lsize == c:
            flags['sym'] = True
            assert top_count == 1
            assert r['pq'] == 0 and e == n and D >= 1
            assert r['W0'] == r['W'] == (n - 2) * (c // 2)
            assert r['F'] == n * (c // 2 - q + r['Lp']) - q * D
            if n == 2:
                assert e == 2 and D == m - 2 and r['W'] == 0
        if c % 2 == 1 and 2 * Lsize == c - 1:
            flags['psym'] = True
            assert top_count == 1
            assert r['pq'] <= 1 and e <= n + 1
            if n >= 3:
                assert 2 * r['F'] >= m * (q * (n - 2) - n) + 2 * q * r['pq']
                assert r['F'] > 0
            if n == 2:
                assert r['pq'] == 1 and e == 3 and D == m - 3
                if m == 3:
                    assert D == 0 and r['F'] == 2 * (q - 1)
    return flags


def main():
    t0 = __import__('time').time()
    cert = {}
    # 1. Exhaustive boxes, with careful restriction to valid q range
    boxes = [(4, 8), (5, 8), (6, 8), (7, 8), (8, 7)]
    total = 0
    per_box = {}
    struct_counts = dict(sym=0, psym=0, med=0, psym_n2_mge4=0, sym_n2=0)
    qge4 = 0
    q23 = 0
    for (m, qmax) in boxes:
        cnt = 0
        for k in gen_kunz(m, qmax):
            if max(k) < 2:
                continue
            r = analyse(k)
            if r['q'] >= 4:
                qge4 += 1
            else:
                q23 += 1
            check_semigroup(r)
            fl = check_structured(r)
            struct_counts['sym'] += int(fl['sym'])
            struct_counts['psym'] += int(fl['psym'])
            struct_counts['med'] += int(fl['med'])
            if fl['psym'] and r['n'] == 2 and r['m'] >= 4:
                struct_counts['psym_n2_mge4'] += 1
            if fl['sym'] and r['n'] == 2:
                struct_counts['sym_n2'] += 1
            cnt += 1
        per_box[f"m<={m},q<={qmax}"] = cnt
        total += cnt
        print('box', m, qmax, cnt, 'elapsed', round(__import__('time').time() - t0, 1))
    cert['boxes'] = per_box
    cert['box_total'] = total
    cert['box_q_ge_4'] = qge4
    cert['box_q_2_3'] = q23
    cert['structured_counts'] = struct_counts
    print('structured counts', struct_counts)
    # 2. dual certificates
    cert['dual_certificates'] = check_dual_certificates()
    print('dual certs', cert['dual_certificates'])
    # 3. n=2 sharp family
    full, wide = check_n2_family()
    cert['n2_family_full'] = full
    cert['n2_family_wide'] = wide
    print('n2 family', full, wide)
    # 4. small-D families
    cert['small_D_families'] = check_small_D_families()
    print('small D families', cert['small_D_families'])
    # 5. closed forms and near-attainment
    hits = check_closed_forms_and_near_attainment()
    cert['near_attainment'] = {k: v for k, v in hits.items()}
    print('near attainment ok')
    # 6. explicit witnesses
    cert['explicit_witnesses'] = check_explicit_witnesses()
    print('explicit witnesses', cert['explicit_witnesses'])
    cert['m4_witnesses'] = check_m4_witnesses()
    cert['m4_chain_table'] = check_m4_chain_table()
    cert['m4_small_table'] = check_m4_small_table()
    cert['m8_band_witnesses'] = check_m8_band_witnesses()
    cert['errata'] = check_errata()
    print('m4 witnesses', cert['m4_witnesses'], 'chain', cert['m4_chain_table'],
          'small', cert['m4_small_table'], 'm8 band', cert['m8_band_witnesses'])
    print('errata', cert['errata'])
    cert['status'] = 'PASS'
    cert['elapsed_s'] = round(__import__('time').time() - t0, 2)
    with open('audit_certificate.json', 'w') as f:
        json.dump(cert, f, indent=2, sort_keys=True)
    print('AUDIT-CLEAN: ALL CHECKS PASSED')
    return 0


if __name__ == '__main__':
    sys.exit(main())

"""Exact integer invariants for numerical semigroups (Python int only).

Definitions follow results/proof-patterns.md §2.1 and results/bacher-farey-2.md §2.1.
"""
from math import comb, gcd


def kunz_ok(k):
    """Check Kunz inequalities for k=(0,k_1,...,k_{m-1})."""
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
    """Yield all Kunz vectors of multiplicity m with k_i in [1,qmax]."""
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
            for a in range(1, i // 2 + 1):
                if k[a] + k[i - a] < v:
                    ok = False
                    break
            if ok:
                for a in range(1, i + 1):
                    s = a + i
                    if s > m and k[a] + v + 1 < k[s - m]:
                        ok = False
                        break
            if ok:
                yield from rec(i + 1)
        k[i] = 0

    yield from rec(1)


def analyse_kunz(k):
    """Return a dict of exact invariants of the numerical semigroup given by k."""
    m = len(k)
    if not kunz_ok(k):
        raise ValueError("invalid Kunz vector: %r" % (k,))
    X = [i + m * k[i] for i in range(m)]
    c = max(X) - m + 1
    q = max(k)
    if q < 2:
        return None
    rho = q * m - c
    assert 0 <= rho < m, (k, c, q, rho)
    # tight indices (decomposable nonzero Apery elements)
    tight = set()
    for i in range(1, m):
        for a in range(1, m):
            b = (i - a) % m
            if b == 0:
                continue
            eps = 1 if a + b >= m else 0
            if k[a] + k[b] + eps == k[i]:
                tight.add(i)
                break
    prim_idx = [i for i in range(1, m) if i not in tight]
    P = sorted([m] + [X[i] for i in prim_idx])
    e = len(P)
    n = sum(1 for p in P if p < c)
    pq = sum(1 for p in P if c <= p < c + m)
    assert e == n + pq
    D = m - e
    assert D == len(tight)
    B = [p for p in P if p < c and p != m]
    assert len(B) == n - 1
    # minimal B-length of every Apery element (exact DP over values)
    maxX = max(X)
    INF = 10 ** 9
    dp = [INF] * (maxX + 1)
    dp[0] = 0
    for v in range(1, maxX + 1):
        best = INF
        for b in B:
            if b <= v and dp[v - b] + 1 < best:
                best = dp[v - b] + 1
        dp[v] = best
    Pset = set(P)
    beta = {}
    bj = {}
    J = 0
    for x in X:
        if x == 0 or x in Pset:
            continue
        r = dp[x]
        assert 2 <= r < INF, (k, x, r)
        j = (x + rho) // m
        beta[(j, r)] = beta.get((j, r), 0) + 1
        bj[j] = bj.get(j, 0) + 1
        J += j
    assert sum(bj.values()) == D
    # profile and |L|
    p = [0] * (q + 1)  # p[j] for 1<=j<=q
    for pp in P:
        lev = (pp + rho) // m
        if lev <= q:
            p[lev] += 1
    Lp = sum((j - 1) * p[j] for j in range(1, q))
    Lsize = sum(max(0, q - (x + rho) // m) for x in X)
    dq = m - pq
    W0 = n * Lsize - q * dq + rho
    W = e * Lsize - c
    assert W == W0 + pq * (Lsize - q)
    F = W0 - rho + n * Lp
    F2 = n * (n - 1) * (q - 1) + (n * q - q) * D - n * J
    assert F == F2, (k, F, F2)
    return dict(m=m, c=c, q=q, rho=rho, X=X, P=P, e=e, n=n, pq=pq, D=D,
                J=J, bj=dict(bj), beta=beta, Lp=Lp, Lsize=Lsize, tau=Lsize - q,
                W0=W0, W=W, F=F, tight=sorted(tight), p=p)


def invariants_from_apery(m, X, rho=None):
    """Check an explicit Apery set X (closure) and return invariants using the
    same exact formulas; X must be a set of m nonnegative integers, one per residue."""
    assert len(X) == m and len(set(X)) == m
    assert set(x % m for x in X) == set(range(m))
    wmap = {x % m: x for x in X}
    for x in X:
        for y in X:
            if x + y < wmap[(x + y) % m]:
                raise ValueError("not closed under addition")
    maxX = max(X)
    c = maxX - m + 1
    if rho is None:
        # infer depth
        q0 = (c + m - 1) // m
        rho = q0 * m - c
    q = (c + rho) // m
    assert q * m - rho == c and 0 <= rho < m
    Xset = set(X)
    P = [m]
    for x in sorted(X):
        if x == 0:
            continue
        dec = False
        for y in X:
            if y == 0 or y >= x:
                continue
            if (x - y) in Xset:
                dec = True
                break
        if not dec:
            P.append(x)
    P = sorted(set(P))
    e = len(P)
    n = sum(1 for p in P if p < c)
    pq = sum(1 for p in P if c <= p < c + m)
    D = m - e
    B = [p for p in P if p < c and p != m]
    maxX = max(X)
    INF = 10 ** 9
    dp = [INF] * (maxX + 1)
    dp[0] = 0
    for v in range(1, maxX + 1):
        best = INF
        for b in B:
            if b <= v and dp[v - b] + 1 < best:
                best = dp[v - b] + 1
        dp[v] = best
    Pset = set(P)
    beta = {}
    bj = {}
    J = 0
    for x in X:
        if x == 0 or x in Pset:
            continue
        r = dp[x]
        assert 2 <= r < INF
        j = (x + rho) // m
        beta[(j, r)] = beta.get((j, r), 0) + 1
        bj[j] = bj.get(j, 0) + 1
        J += j
    assert sum(bj.values()) == D
    p = [0] * (q + 1)
    for pp in P:
        lev = (pp + rho) // m
        if lev <= q:
            p[lev] += 1
    Lp = sum((j - 1) * p[j] for j in range(1, q))
    Lsize = sum(max(0, q - (x + rho) // m) for x in X)
    dq = m - pq
    W0 = n * Lsize - q * dq + rho
    W = e * Lsize - c
    F = W0 - rho + n * Lp
    F2 = n * (n - 1) * (q - 1) + (n * q - q) * D - n * J
    assert F == F2
    return dict(m=m, c=c, q=q, rho=rho, X=X, P=P, e=e, n=n, pq=pq, D=D, J=J,
                bj=dict(bj), beta=beta, Lp=Lp, Lsize=Lsize, tau=Lsize - q,
                W0=W0, W=W, F=F)


def Bqk(n, q, k):
    return (q - k) * (n * n - comb(n + k - 1, k))


def Bq(n, q):
    return min(Bqk(n, q, k) for k in range(1, q + 1))


def Phi(n, q):
    return n * n - comb(n + q - 2, q - 1)


def Fk(k, n, q):
    if k <= (q + 1) // 2:
        return comb(n + k - 1, k) * (n * (q + 1 - 2 * k) + 2 * k - q) - n
    a = q + 1 - k
    return a * comb(n + a - 1, a) + (k - q) * comb(n + k - 1, k) - n


def Lq(n, q):
    return min(Fk(k, n, q) for k in range(1, q + 1))


def Dk(n, k):
    """Sum_{r=2}^k B_r = C(n+k-1,k) - n (with D_1=0)."""
    return comb(n + k - 1, k) - n


def F_band(n, q, D):
    """Piecewise-linear band-polytope D-bound (a Fraction)."""
    from fractions import Fraction
    if n == 1:
        return Fraction(0)
    assert 0 <= D <= Dk(n, q), (n, q, D, Dk(n, q))
    k = 1
    while k < q and Dk(n, k + 1) < D:
        k += 1
    if k == q:
        return Fraction(Bqk(n, q, q))
    denom = comb(n + k - 1, k + 1)  # B_{k+1}
    theta = Fraction(D - Dk(n, k), denom)
    return (1 - theta) * Bqk(n, q, k) + theta * Bqk(n, q, k + 1)


def f_n2(q, D):
    """Exact n=2 D-stratified minimum formula (D>=1)."""
    R = D + 1
    return 2 * ((q + R - 1) // R) - D - 3 + gcd(q, R)

#!/usr/bin/env python3
"""Exact invariants for numerical semigroups, used by the proof-pattern verifiers.

All arithmetic is Python integer arithmetic.  No floating point is used.
"""
from math import comb

def gen_kunz(m, qmax):
    """All valid Kunz vectors (x_1,...,x_{m-1}) with 1<=x_i<=qmax, x[0]=0."""
    x = [0] * m
    out = []
    def rec(i):
        if i == m:
            out.append(tuple(x)); return
        for v in range(1, qmax + 1):
            x[i] = v; ok = True
            # x_i+x_j >= x_{i+j} for i+j<m
            for a in range(1, i // 2 + 1):
                if x[a] + x[i - a] < v:
                    ok = False; break
            # x_i+x_j+1 >= x_{i+j-m} for i+j>m
            if ok:
                for a in range(1, i + 1):
                    if a + i >= m and x[a] + x[i] + 1 < x[a + i - m]:
                        ok = False; break
            if ok: rec(i + 1)
        x[i] = 0
    rec(1)
    return out

def mask_range(lo, hi):
    """Bitmask with bits lo,...,hi-1 set."""
    if hi <= lo: return 0
    return ((1 << (hi - lo)) - 1) << lo

def invariants_from_mask(inS, m, c, want_bands=False):
    """Compute invariants from a boolean membership list for S cap [0,c+m).

    inS[s] must be True for 0<=s<c exactly when s in S, and True for c<=s<c+m.
    """
    lim = c + m
    assert len(inS) >= lim
    q = -(-c // m)
    rho = q * m - c
    assert 0 <= rho < m
    # S* bitmask
    Sstar = 0
    for s in range(m, lim):
        if inS[s]: Sstar |= 1 << s
    # Minkowski sum S*+S* by bit shifts
    sums = 0
    t = Sstar
    while t:
        lsb = t & -t
        u = lsb.bit_length() - 1
        t ^= lsb
        sums |= Sstar << u
    sums &= (1 << lim) - 1
    P = [s for s in range(m, lim) if inS[s] and not ((sums >> s) & 1)]
    Dq = (sums & mask_range(c, c + m)).bit_count()
    L = sum(1 for s in range(c) if inS[s])
    n = sum(1 for p in P if p < c)
    pq = sum(1 for p in P if p >= c)
    e = len(P)
    W0 = n * L - q * Dq + rho
    W = e * L - c
    Delta = c - n * L
    d_q = m - pq
    X = [s for s in range(lim) if inS[s] and (s == 0 or not inS[s - m])]
    assert len(X) == m, (m, c, len(X))
    Pset = set(P)
    lvl = lambda s: (s + rho) // m
    pj = [0] * (q + 1)
    for p in P:
        if p < c: pj[lvl(p)] += 1
    assert sum(pj[1:q]) == n
    alpha = [0] * (q + 1)
    for x in X:
        j = lvl(x)
        assert 0 <= j <= q, (m, c, x, j)
        if j <= q - 1: alpha[j] += 1
        elif x not in Pset: alpha[q] += 1
    assert alpha[0] == 1
    if q >= 2:
        assert sum(alpha) == d_q == m - pq, (q, sum(alpha), d_q, m - pq)
    else:
        assert d_q == 0 and sum(alpha) == 1, (q, sum(alpha), d_q, m - pq)
    Lp = sum((j - 1) * pj[j] for j in range(1, q))
    z = dict(m=m, c=c, q=q, rho=rho, n=n, pq=pq, e=e, L=L, Dq=Dq, d_q=d_q,
             W0=W0, W=W, Delta=Delta, pj=pj, alpha=alpha, Lp=Lp,
             P=P, X=X, inS=list(inS[:lim]))
    if want_bands:
        B = [p for p in P if p < c and p != m]
        # exact minimal-length sums of B
        beta = {}
        cur = 0  # sums of exactly r elements of B (r=1 initially)
        for b in B: cur |= 1 << b
        shorter = 1 | cur  # all sums of at most r elements (including 0)
        for r in range(2, q + 1):
            nxt = 0
            for b in B:
                nxt |= cur << b
            nxt &= (1 << lim) - 1
            new = nxt & ~shorter
            # count new X-elements (with level <= q; X_q\P for j=q)
            tt = new
            while tt:
                lsb = tt & -tt
                s = lsb.bit_length() - 1
                tt ^= lsb
                if s >= m and not inS[s - m]:
                    j = lvl(s)
                    if 1 <= j <= q and (j <= q - 1 or s not in Pset):
                        beta[(j, r)] = beta.get((j, r), 0) + 1
            shorter |= nxt
            cur = nxt
            if not cur: break
        b = [0] * (q + 1)
        for (j, r), val in beta.items():
            if j <= q: b[j] += val
        T = [0] * (q + 1)
        h = {}
        for r in range(2, q + 1):
            T[r] = sum(beta.get((j, r), 0) for j in range(r, q + 1))
            for w in range(1, q + 1):
                h[(r, w)] = sum(beta.get((j, r), 0)
                                for j in range(r, min(q, r + w - 1) + 1))
        # accounting identities: alpha_1=p_1-1, alpha_j=p_j+b_j (2<=j<=q-1),
        # alpha_q=b_q (the identity alpha_1=p_1-1 requires q>=2, since for q=1
        # the index 1 is the top level q)
        for j in range(1, q):
            if j == 1:
                assert alpha[j] == pj[j] - 1
            else:
                assert alpha[j] == pj[j] + b[j], (j, alpha[j], pj[j], b[j])
        assert alpha[q] == b[q], (alpha[q], b[q])
        z.update(beta=beta, b=b, T=T, h=h)
    return z

def invariants_from_kunz(x, m, want_bands=False):
    # x length m, x[0]=0
    w = [0] + [i + m * x[i] for i in range(1, m)]
    c = max(w) - m + 1
    lim = c + m
    inS = [False] * lim
    for s in range(lim):
        r = s % m
        if s == 0 or s >= w[r]: inS[s] = True
    return invariants_from_mask(inS, m, c, want_bands=want_bands)

def invariants_from_gens(gens, c, want_bands=False):
    gens = sorted(set(gens))
    m = gens[0]
    lim = c + m
    reach = [False] * lim
    reach[0] = True
    for v in range(lim):
        if reach[v]:
            for g in gens:
                if v + g < lim: reach[v + g] = True
    if c > 0 and reach[c - 1]:
        return None  # conductor is smaller than c
    for s in range(c, lim): reach[s] = True
    return invariants_from_mask(reach, m, c, want_bands=want_bands)

def Phi(q, n):
    return n * n - comb(n + q - 2, q - 1)

def Bterm(q, n, k):
    return (q - k) * (n * n - comb(n + k - 1, k))

def Bfun(q, n):
    return min(Bterm(q, n, k) for k in range(1, q + 1))

def Lterm(q, n, k):
    """F_k(q,n): exact band-polytope minimum term (homology-resolutions-3 Thm 4.1)."""
    Hk = comb(n + k - 1, k)
    if 2 * k <= q + 1:
        return Hk * (n * (q + 1 - 2 * k) + 2 * k - q) - n
    a = q + 1 - k
    Ha = comb(n + a - 1, a)
    return a * Ha + (k - q) * Hk - n

def Lfun(q, n):
    return min(Lterm(q, n, k) for k in range(1, q + 1))

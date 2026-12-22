"""Exact integer verification library for the node W0(S) >= -p_q(S).

All quantities are computed from first principles (Apéry set / minimal generators)
in exact Python integers.  No floating point is used anywhere.
"""
from math import gcd


def semigroup_from_generators(gens, bound):
    """Return the sorted list of elements of <gens> in [0,bound] (exact closure)."""
    reach = [False] * (bound + 1)
    reach[0] = True
    gens = sorted(set(g for g in gens if g > 0))
    for x in range(bound + 1):
        if reach[x]:
            for g in gens:
                y = x + g
                if y <= bound:
                    reach[y] = True
    return reach


def semigroup_from_kunz(m, k):
    """k: tuple (k_1,...,k_{m-1}) with k_r >= 1.  Returns (ok, data dict or None).
    Checks the Kunz conditions k_{i+j mod m} <= k_i + k_j + eps."""
    assert len(k) == m - 1
    for v in k:
        if v < 1:
            return False, None
    for i in range(1, m):
        for j in range(1, m):
            r = (i + j) % m
            eps = 1 if i + j >= m else 0
            kr = 0 if r == 0 else k[r - 1]
            if kr > k[i - 1] + k[j - 1] + eps:
                return False, None
    return True, kunz_data(m, k)


def aperm(m, k):
    w = [0] * m
    for r in range(1, m):
        w[r] = r + m * k[r - 1]
    return w


def invariants_from_apery(m, w):
    """Compute all invariants exactly from the Apéry set w_0=0,w_1,...,w_{m-1}."""
    assert len(w) == m and w[0] == 0
    for r in range(1, m):
        assert (w[r] - r) % m == 0 and w[r] > 0
    mx = max(w)
    F = mx - m
    c = F + 1
    # elements of S up to c+m:  w_r + j*m
    B = c + m
    inS = [False] * (B + 1)
    for r in range(m):
        x = w[r]
        while x <= B:
            inS[x] = True
            x += m
    for x in range(c, B + 1):
        assert inS[x], "conductor check failed"
    assert not inS[c - 1] or c == 0
    q = (c + m - 1) // m
    rho = q * m - c
    L = [x for x in range(c) if inS[x]]
    # minimal generators: x in S*, x = a+b with a,b in S* impossible
    Ssmall = [x for x in range(B + 1) if inS[x]]
    Ssmall_set = set(Ssmall)
    P = []
    for x in Ssmall:
        if x == 0:
            continue
        ok = True
        for s in Ssmall[1:]:
            if s >= x:
                break
            if x - s in Ssmall_set:
                ok = False
                break
        if ok:
            P.append(x)
    P = [x for x in P if x <= B]
    e = len(P)
    n = sum(1 for x in P if x < c)
    pj = []
    for j in range(0, q + 1):
        lo = j * m - rho
        hi = (j + 1) * m - rho
        pj.append(sum(1 for x in P if lo <= x < hi))
    pq = pj[q]
    # d_q directly as |(S*+S*) cap I_q|
    dq_direct = 0
    for x in range(c, c + m):
        # x in I_q
        assert c <= x < c + m
        dec = any((x - s) in Ssmall_set and (x - s) > 0 and (x - s) < x for s in Ssmall if 0 < s < x)
        if dec:
            dq_direct += 1
    dq = m - pq
    assert dq == dq_direct, (dq, dq_direct)
    nL = n * len(L)
    W0 = nL - q * dq + rho
    W = e * len(L) - c
    Delta = c - nL
    slack = W0 + pq
    assert slack == (q + 1) * pq - Delta
    assert W == W0 + pq * (len(L) - q)
    return dict(m=m, c=c, F=F, q=q, rho=rho, L=len(L), Lset=L, P=P, e=e, n=n,
                pj=pj, pq=pq, dq=dq, W0=W0, W=W, Delta=Delta, slack=slack,
                k=tuple((w[r] - r) // m for r in range(1, m)))


def kunz_data(m, k):
    return invariants_from_apery(m, aperm(m, k))


def print_inv(d):
    keys = ['m','c','q','rho','L','e','n','pj','pq','dq','W0','W','Delta','slack']
    return ' '.join(f"{x}={d[x]}" for x in keys)

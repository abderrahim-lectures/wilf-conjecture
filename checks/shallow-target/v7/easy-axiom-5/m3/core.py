"""Exact numerical-semigroup and S-ideal utilities (member m3, swarm smxyihfw5).

All arithmetic is exact Python integer arithmetic; no floating point anywhere.
Conventions follow results/easy-axiom-3.md / tasks/EASY-AXIOM-4.md.
"""
from itertools import product


def valid_kunz(k):
    m = len(k)
    if k[0] != 0 or any(k[r] < 1 for r in range(1, m)):
        return False
    for a in range(1, m):
        for b in range(1, m):
            r = (a + b) % m
            carry = 1 if a + b >= m else 0
            if k[r] > k[a] + k[b] + carry:
                return False
    return True


def stats(k):
    """Invariants of the semigroup with Kunz vector k (k[0]=0)."""
    k = list(k)
    if not valid_kunz(k):
        return None
    m = len(k)
    w = [0] + [k[r] * m + r for r in range(1, m)]
    M = max(w)
    c = M - m + 1
    q = (c + m - 1) // (m if m else 1)
    rho = q * m - c
    # decomposable nonzero Apery residues
    dec = [False] * m
    for a in range(1, m):
        for b in range(1, m):
            s = w[a] + w[b]
            r = s % m
            if w[r] == s:
                dec[r] = True
    prim = [False] * m
    for r in range(1, m):
        prim[r] = not dec[r]
    P = sorted([m] + [w[r] for r in range(1, m) if prim[r]])
    e = len(P)
    s_dec = m - e
    g = sum(k[1:])
    ell = c - g
    L = [x for x in range(c) if x == 0 or x >= w[x % m]]
    assert len(L) == ell
    n = sum(1 for p in P if p < c)
    alpha = []
    for j in range(q):
        lo, hi = j * m - rho, (j + 1) * m - rho
        alpha.append(sum(1 for x in w if lo <= x < hi))
    lo, hi = q * m - rho, (q + 1) * m - rho
    alpha_q = sum(1 for x in w if lo <= x < hi and not prim[x % m])
    p_q = sum(1 for p in P if p != m and lo <= p < hi)
    Sigma = sum(alpha[1:q])
    D_prof = sum((q - 1 - i) * alpha[i] for i in range(1, q - 1))
    D_q = sum(q - k[r] for r in range(1, m))
    W = e * ell - c
    W0 = n * ell - q * (1 + Sigma + alpha_q) + rho
    d_q = 1 + Sigma + alpha_q
    if q >= 2:
        assert d_q == m - p_q
        assert e == n + p_q
        assert ell == q + Sigma + D_prof
        assert m == 1 + Sigma + alpha_q + p_q
        assert s_dec == 1 + Sigma + alpha_q - n
        assert D_q == ell - q + rho
        assert W == e * D_q - s_dec * q - (e - 1) * rho
        assert W0 == n * ell - q * d_q + rho
        assert W == W0 + p_q * (ell - q)
        assert q * W == ell * W0 - (ell - q) * (n * ell - c)
    return dict(m=m, c=c, q=q, rho=rho, e=e, s=s_dec, n=n, ell=ell, g=g,
                P=P, k=k, w=w, alpha=alpha, alpha_q=alpha_q, p_q=p_q,
                Sigma=Sigma, D_prof=D_prof, D_q=D_q, W=W, W0=W0, L=L,
                F=M - m, prim=prim, dec=dec)


def ideal_stats(st, lam):
    """Invariants of the S-ideal E with Apery boundary vector lam (relative to w)."""
    w = st['w']; m = st['m']
    if lam[0] < 1 or any(x < 0 for x in lam):
        return None
    cvec = [w[i] + lam[i] * m for i in range(m)]
    for i in range(m):
        ci = cvec[i]
        for j in range(1, m):
            if ci + w[j] < cvec[(i + j) % m]:
                return None
    M = max(w); e = st['e']; ell = st['ell']; W = st['W']
    cS = st['c']; g = st['g']
    delta = sum(lam)
    Cmax = max(cvec)
    alpha = max(0, Cmax - M)
    r = 0
    for i in range(m):
        minimal = True
        for j in range(m):
            if i == j:
                continue
            d = cvec[i] - cvec[j]
            if d > 0 and d >= w[(i - j) % m]:
                minimal = False
                break
        if minimal:
            r += 1
    eta = ell + alpha - delta
    slack = 2 * r * ell + 2 * (e + r - 1) * alpha + 2 * W - (e + r) * delta
    F_er = e * e - e - r * r + 3 * r
    Gm = (e + r) * (ell + eta) - 2 * cS
    Hm = (e + 1) * (ell + eta) - 2 * cS
    slack0 = 2 * r * ell + 2 * (e + r - 1) * alpha - (e + r) * delta
    assert slack == 2 * W + 2 * r * eta + 2 * (e - 1) * alpha - (e - r) * delta
    assert slack == (e + r) * (ell + eta) - 2 * cS + (e + r - 2) * alpha
    assert slack == (e + r - 2) * delta + 2 * (e + r - 1) * eta - 2 * g
    assert slack - F_er == 2 * ((e + r - 1) * eta - g - 1) + (e + r - 2) * (delta - (e - r + 1))
    return dict(r=r, delta=delta, alpha=alpha, eta=eta, slack=slack,
                F_er=F_er, Gm=Gm, Hm=Hm, slack0=slack0, cvec=cvec, lam=tuple(lam),
                delta_ge=delta - (e - r + 1))


def ideal_from_B(w, B):
    """Boundary vector lambda of the S-ideal E = union_{b in B} (b + S)."""
    m = len(w)
    cvec = [None] * m
    for b in B:
        rb = b % m
        for i in range(m):
            val = b + w[(i - rb) % m]
            if cvec[i] is None or val < cvec[i]:
                cvec[i] = val
    return tuple((cvec[i] - w[i]) // m for i in range(m))


def enum_kunz(m, Q):
    """All valid Kunz vectors of length m with max k_r <= Q (incremental DFS)."""
    k = [0] * m

    def bt(t):
        if t == m:
            yield tuple(k)
            return
        for val in range(1, Q + 1):
            k[t] = val
            ok = True
            for a in range(1, t):
                b = (t - a) % m
                if b == 0 or b >= t:
                    continue
                carry = 1 if a + b >= m else 0
                if k[t] > k[a] + k[b] + carry:
                    ok = False
                    break
            if not ok:
                continue
            for b in range(1, t + 1):
                r = (t + b) % m
                if r == 0 or r >= t:
                    continue
                carry = 1 if t + b >= m else 0
                if k[r] > k[t] + k[b] + carry:
                    ok = False
                    break
            if not ok:
                continue
            yield from bt(t + 1)
        k[t] = 0

    yield from bt(1)

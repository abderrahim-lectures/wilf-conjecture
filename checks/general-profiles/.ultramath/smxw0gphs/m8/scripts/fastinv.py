"""Fast exact invariants from a Kunz vector (no explicit S)."""
from math import comb

def phi_q(q, n):
    return -comb(n, 3) - sum(comb(n + r - 2, r) for r in range(4, q))

def inv_kunz(m, x):
    """x: tuple (x_1..x_{m-1}). Returns dict of invariants."""
    Ap = [0] + [m * x[i-1] + i for i in range(1, m)]
    if len(set(Ap)) != m:
        return None
    mx = max(Ap)
    c = mx - m + 1
    q = -(-c // m)
    rho = q * m - c
    # P: p in Ap\{0} with p - w not in S for all w in Ap\{0}
    P = []
    for p in Ap[1:]:
        prim = True
        for w in Ap[1:]:
            if w >= p:
                break
            d = p - w
            # d in S iff d >= Ap[d % m]
            if d >= Ap[d % m]:
                prim = False
                break
        if prim:
            P.append(p)
    e = len(P)
    Pset = set(P)
    # block index
    def blk(a):
        return (a + rho) // m
    alpha = [0] * (q + 1)
    for a in Ap:
        j = blk(a)
        if j <= q - 1:
            alpha[j] += 1
        elif j == q:
            if a not in Pset:
                alpha[q] += 1
    p = [0] * (q + 1)
    for a in P:
        j = blk(a)
        if j <= q:
            p[j] += 1
    n = sum(p[1:q])
    assert e == n + p[q], (e, n, p[q])
    Lsize = sum((q - j) * alpha[j] for j in range(q))
    d_q = m - p[q]
    W0 = n * Lsize - q * d_q + rho
    return dict(m=m, c=c, q=q, rho=rho, e=e, n=n, Lsize=Lsize, alpha=alpha, p=p,
                d_q=d_q, W0=W0, phi=phi_q(q, n), slack=W0 - phi_q(q, n))

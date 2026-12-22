"""Exact invariants of a numerical semigroup from its Kunz vector.
Ints only.  Conventions (Eliahou 2018):
  m = multiplicity, Ap = {w_0=0<w_1<...<w_{m-1}}, w_i == i mod m
  c = max Ap - m + 1, q = ceil(c/m), rho = q*m - c
  P = minimal generators = {m} u {minimal nonzero Apery elements}
  I_j = [j m - rho, (j+1) m - rho),  alpha_j = |X_j| (j<=q-1), alpha_q = |X_q \ P|
  d_q = m - p_q = sum_{j<=q} alpha_j,  |L| = sum_{j<q} (q-j) alpha_j
  n = |P ∩ L| = sum_{j=1}^{q-1} p_j,  W0 = n|L| - q d_q + rho
"""
from math import comb

def phi(q, n):
    return -comb(n, 3) - sum(comb(n + r - 2, r) for r in range(4, q))

def kunz_ok(m, x):
    if any(v < 1 for v in x):
        return False
    w = [0] + [m * v + i for i, v in enumerate(x, start=1)]
    for i in range(1, m):
        for j in range(1, m):
            if w[i] + w[j] < w[(i + j) % m]:
                return False
    return True

def gen_kunz(m, Q, depth=None):
    """All Kunz vectors x_1..x_{m-1} with 1<=x_i<=Q satisfying Kunz; depth filter optional."""
    x = [0] * (m + 1)
    out = []
    def rec(s):
        if s == m:
            Ap = [0] + [m * x[i] + i for i in range(1, m)]
            c = max(Ap) - m + 1
            if depth is None or -(-c // m) == depth:
                out.append(tuple(x[1:m]))
            return
        for v in range(1, Q + 1):
            ok = True
            for a in range(1, s):
                if x[a] + x[s - a] < v:
                    ok = False; break
            if ok:
                for b in range(max(1, m + 1 - s), s + 1):
                    if x[b] + v + 1 < x[s + b - m]:
                        ok = False; break
            if ok:
                x[s] = v
                rec(s + 1)
        x[s] = 0
    rec(1)
    return out

def inv(m, x):
    """Invariants from Kunz vector x (length m-1).  Returns dict or None if invalid."""
    w = [0] + [m * v + i for i, v in enumerate(x, start=1)]
    for i in range(1, m):
        for j in range(1, m):
            if w[i] + w[j] < w[(i + j) % m]:
                return None
    Ap = sorted(w)
    mx = Ap[-1]
    c = mx - m + 1
    q = -(-c // m)
    rho = q * m - c
    # P = {m} u minimal nonzero Apery elements (Ap-poset minimal)
    P = [m]
    for p in w[1:]:
        if p == 0:
            continue
        prim = True
        for a in w[1:]:
            if a == p or a > p:
                continue
            d = p - a
            if d >= w[d % m]:      # d in S
                prim = False
                break
        if prim:
            P.append(p)
    P = sorted(set(P))
    Pset = set(P)
    def blk(a):
        return (a + rho) // m
    alpha = [0] * (q + 1)
    for a in Ap:
        j = blk(a)
        if j <= q - 1:
            alpha[j] += 1
        elif j == q and a not in Pset:
            alpha[q] += 1
    p = [0] * (q + 1)
    for a in P:
        j = blk(a)
        if j <= q:
            p[j] += 1
    n = sum(p[1:q])
    e = len(P)
    assert e == n + p[q]
    Lsize = sum((q - j) * alpha[j] for j in range(q))
    if q >= 2:
        assert sum(alpha) == m - p[q]
    d_q = m - p[q]
    W0 = n * Lsize - q * d_q + rho
    return dict(m=m, c=c, q=q, rho=rho, e=e, n=n, Lsize=Lsize, alpha=alpha,
                p=p, d_q=d_q, W0=W0, phi=phi(q, n), slack=W0 - phi(q, n),
                P=P, Ap=Ap)

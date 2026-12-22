"""Exact numerical semigroup utilities (my own, for swarm smxwhtr8z m5)."""
from itertools import combinations


def apery_ok(w):
    m = len(w)
    if w[0] != 0:
        return False
    for r in range(m):
        if w[r] % m != r % m or w[r] < 0:
            return False
    for i in range(m):
        wi = w[i]
        for j in range(m):
            if wi + w[j] < w[(i + j) % m]:
                return False
    return True


def in_S(v, w, m):
    return v >= 0 and w[v % m] <= v


def invariants(w):
    m = len(w)
    assert apery_ok(w), "not a valid Apery array"
    Xnz = [x for x in w if x != 0]
    sumset = set()
    for i in Xnz:
        for j in Xnz:
            sumset.add(i + j)
    P = [m] + sorted(x for x in Xnz if x not in sumset)
    cmax = max(w)
    c = cmax - m + 1
    assert not in_S(c - 1, w, m)
    q = -(-c // m)
    rho = q * m - c
    assert 0 <= rho < m

    def level(x):
        return (x + rho) // m

    alpha = [0] * (q + 1)
    for x in w:
        j = level(x)
        if j < q:
            alpha[j] += 1
        else:
            assert j == q
            if x not in P:
                alpha[q] += 1
    Pi = [0] * (q + 1)
    Plevels = [[] for _ in range(q + 1)]
    for x in P:
        j = level(x)
        Pi[j] += 1
        Plevels[j].append(x)
    L = sum(1 for v in range(c) if in_S(v, w, m))
    assert L == sum((q - i) * alpha[i] for i in range(q))
    n = sum(Pi[1:q])
    pq = Pi[q] if q < len(Pi) else 0
    dq = m - pq
    if q >= 2:
        assert dq == sum(alpha)
    W0 = n * L - q * dq + rho
    W = (n + pq) * L - c
    assert W == W0 + pq * (L - q)
    C = set()
    for x in w:
        j = level(x)
        if j <= q - 1:
            C.add(x - j * m)
        else:
            if x not in P:
                C.add(x - q * m)
    Ptop = set(x - q * m for x in Plevels[q])
    W0set = set(range(-rho, m - rho))
    if q >= 2:
        assert C | Ptop == W0set and not (C & Ptop)
    return dict(m=m, c=c, q=q, rho=rho, P=P, Ptop=Plevels[q], alpha=alpha,
                Pi=Pi, L=L, n=n, pq=pq, dq=dq, W0=W0, W=W, C=C,
                Plevels=Plevels)


def apery_of_truncated(gens, m, c):
    """Apery set wrt m of T = (<gens> cap [0,c)) union [c,inf)."""
    mask = (1 << c) - 1
    reach = 1
    while True:
        nxt = reach
        for g in gens:
            nxt |= (reach << g)
        nxt &= mask
        if nxt == reach:
            break
        reach = nxt
    if (reach >> (c - 1)) & 1:
        return None
    w = [0] * m
    for r in range(m):
        w[r] = c + ((r - c) % m)
    x = reach
    while x:
        low = x & -x
        v = low.bit_length() - 1
        r = v % m
        if w[r] > v:
            w[r] = v
        x ^= low
    return tuple(w)


def concentrated_q4(m, rho, Delta):
    """Build S = <m, m+d (d in Delta)> capped at c=4m-rho; return invariants or None."""
    c = 4 * m - rho
    gens = [m] + [m + d for d in Delta]
    w = apery_of_truncated(gens, m, c)
    if w is None:
        return None
    inv = invariants(w)
    if inv['q'] != 4:
        return None
    Pbelow = [x for x in inv['P'] if x < c]
    if Pbelow != [m] + sorted(m + d for d in Delta):
        return None
    return inv

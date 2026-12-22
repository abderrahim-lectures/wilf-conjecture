"""Fast exact evaluation of concentrated semigroups S = <m, m+t_1..m+t_{n-1}> U [c,inf).

Concentrated = all n generators below the conductor lie in level 1 (p_1 = n).
Exact integer arithmetic only.
"""
import heapq
from math import comb


def ceil_div(a, b):
    return -((-a) // b)


def apery(gens, m, c):
    """Apery set of S = <gens> U [c,inf) w.r.t. m = min(gens): sorted list."""
    INF = float('inf')
    dist = [None] * m
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d != dist[r]:
            continue
        for g in gens:
            nr = (r + g) % m
            nd = d + g
            if dist[nr] is None or nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    out = []
    for r in range(m):
        block = c + ((r - c) % m)
        v = dist[r]
        out.append(v if (v is not None and v < block) else block)
    return out


def invariants(gens, c):
    """Exact invariants of S = <gens> U [c,inf), gens = minimal generators < c."""
    m = min(gens)
    q = ceil_div(c, m)
    rho = q * m - c
    X = sorted(apery(gens, m, c))
    dist = [0] * m
    for x in X:
        dist[x % m] = x

    def inS(x):
        return x >= 0 and x >= dist[x % m]

    # minimal generators: m, and x in X\{0} with x - g not in S for all g in gens
    P = [m]
    for x in X:
        if x == 0:
            continue
        ok = True
        for g in gens:
            y = x - g
            if y > 0 and y >= dist[y % m]:
                ok = False
                break
        if ok:
            P.append(x)
    P_below = [x for x in P if x < c]
    P_top = [x for x in P if x >= c]
    n = len(P_below)
    alpha = [0] * (q + 1)
    Xlev = {}
    for x in X:
        lev = (x + rho) // m
        Xlev.setdefault(lev, []).append(x)
        if lev <= q - 1:
            alpha[lev] += 1
    Pset = set(P)
    alpha_q = len([x for x in Xlev.get(q, []) if x not in Pset])
    e = [0] * q
    p = [0] * q
    for x in P_below:
        lev = (x + rho) // m
        p[lev] += 1
        if x != m:
            e[lev] += 1
    p_q = len(P_top)
    d_q = sum(alpha[:q]) + alpha_q
    L = sum((q - i) * alpha[i] for i in range(q))
    W0 = n * L - q * d_q + rho
    Phi = n * n - comb(n + q - 2, q - 1)
    b = [0] * (q + 1)
    for j in range(1, q):
        b[j] = alpha[j] - e[j]
    b[q] = alpha_q
    D = sum(b[2:q + 1])
    J = sum(j * b[j] for j in range(2, q + 1))
    Lp = sum((j - 1) * p[j] for j in range(1, q))
    K = n * (n - 1) * (q - 1) + comb(n + q - 2, q - 1) - n * n
    G = K + rho - n * Lp + (n - 1) * q * D - n * J
    assert G == W0 - Phi
    return dict(m=m, c=c, q=q, rho=rho, n=n, alpha=alpha, alpha_q=alpha_q, p=p,
                p_q=p_q, e=e, b=b, D=D, J=J, Lp=Lp, L=L, d_q=d_q, W0=W0,
                Phi=Phi, G=G, P=P, X=X)


if __name__ == "__main__":
    d = invariants([4677, 5681, 5682, 5737, 5747], 52794)
    print({k: d[k] for k in ("m", "c", "q", "rho", "n", "L", "d_q", "W0", "Phi", "G")})
    print("alpha", d["alpha"], "b", d["b"], "p", d["p"])

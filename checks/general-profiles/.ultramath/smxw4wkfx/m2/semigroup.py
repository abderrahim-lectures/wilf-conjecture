"""Exact integer toolkit for numerical semigroups S = <G> union [c,infinity).

All quantities are Python ints / Fractions; no floating point in any check.
Definitions follow results/general-profiles.md section 1.
"""
from fractions import Fraction
import heapq
from math import comb


def ceil_div(a, b):
    return -((-a) // b)


def apery_wrt_m(gens, m):
    """Apery set Ap(<gens>, m) as list dist[r] = smallest element = r mod m.
    Requires min(gens) == m and gcd(gens) == 1."""
    assert min(gens) == m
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
    return dist


def apery_truncated(gens, c):
    """Apery set of S = <gens> union [c, infinity) w.r.t. m = min(gens).
    Returns sorted list X (with X[0] = 0)."""
    m = min(gens)
    dG = apery_wrt_m(gens, m)
    dist = []
    for r in range(m):
        block = c + ((r - c) % m)   # smallest element of [c, c+m) = r mod m
        v = dG[r]
        dist.append(v if (v is not None and v < block) else block)
    return sorted(dist)


def is_in_S(x, dist, m):
    if x < 0:
        return False
    return x >= dist[x % m]


def semigroup_data(gens, c):
    """Full exact invariants of S = <gens> union [c, infinity), gens the minimal
    generators with all < c (m = min(gens))."""
    gens = sorted(set(gens))
    m = gens[0]
    assert all(g < c for g in gens)
    q = ceil_div(c, m)
    rho = q * m - c
    assert 0 <= rho < m
    X = apery_truncated(gens, c)
    assert len(X) == m
    dist = [None] * m
    for x in X:
        dist[x % m] = x
    assert dist[0] == 0
    conductor_ok = not is_in_S(c - 1, dist, m)
    Xlev = {}
    for x in X:
        lev = (x + rho) // m
        Xlev.setdefault(lev, []).append(x)
    # decomposable Apery elements: x = y + z with y,z in X\{0}
    Xs = set(X)
    decomposable = set()
    Xnz = [x for x in X if x > 0]
    for y in Xnz:
        for z in Xnz:
            s = y + z
            if s in Xs:
                decomposable.add(s)
    P = sorted([m] + sorted(set(Xnz) - decomposable))

    def lev(x):
        return (x + rho) // m

    P_below = [p for p in P if p < c]
    P_top = [p for p in P if p >= c]
    assert all(p < c + m for p in P_top)
    n = len(P_below)
    alpha = {}
    for j in range(q):
        alpha[j] = len(Xlev.get(j, []))
    alpha_q = len([x for x in Xlev.get(q, []) if x not in set(P)])
    p = {}
    for j in range(q):
        p[j] = len([x for x in P_below if lev(x) == j])
    p_q = len(P_top)
    e = {}
    for j in range(q):
        e[j] = len([x for x in P_below if lev(x) == j and x != m])
    d_q = sum(alpha[i] for i in range(q)) + alpha_q
    L_size = sum((q - i) * alpha[i] for i in range(q))
    W0 = n * L_size - q * d_q + rho
    Phi = n * n - comb(n + q - 2, q - 1)
    Lp = sum((j - 1) * p[j] for j in range(1, q))
    b = {}
    for j in range(1, q):
        b[j] = alpha[j] - e[j]
    b[q] = alpha_q
    D = sum(b[j] for j in range(2, q + 1))
    J = sum(j * b[j] for j in range(2, q + 1))
    K = n * (n - 1) * (q - 1) + comb(n + q - 2, q - 1) - n * n
    G = K + rho - n * Lp + (n - 1) * q * D - n * J
    assert G == W0 - Phi, (G, W0 - Phi)
    assert W0 == n * L_size + rho - q * (D + n), (W0, n * L_size + rho - q * (D + n))
    # |L| = |S cap [0,c)| (direct, small m only)
    L_direct = 0
    for x in range(c):
        if is_in_S(x, dist, m):
            L_direct += 1
    assert L_direct == L_size, (L_direct, L_size)
    return dict(
        gens=gens, m=m, c=c, q=q, rho=rho, n=n, conductor_ok=conductor_ok,
        X=X, alpha=alpha, alpha_q=alpha_q, p=p, p_q=p_q, e=e, b=b, D=D, J=J,
        Lp=Lp, L=L_size, d_q=d_q, W0=W0, Phi=Phi, G=G, K=K, P=P,
        P_below=P_below, P_top=P_top, Xlev=Xlev,
    )


def report(d):
    print(f"gens={d['gens']} m={d['m']} c={d['c']} q={d['q']} rho={d['rho']} n={d['n']}")
    print(f"  |L|={d['L']} d_q={d['d_q']} W0={d['W0']} Phi={d['Phi']} G={d['G']}")
    print(f"  alpha={[d['alpha'][i] for i in range(d['q'])]+[d['alpha_q']]}")
    print(f"  p={[d['p'][i] for i in range(d['q'])]+[d['p_q']]}")
    print(f"  b={[d['b'][i] for i in range(1,d['q']+1)]} D={d['D']} J={d['J']} Lp={d['Lp']}")
    print(f"  conductor_ok={d['conductor_ok']}")


if __name__ == "__main__":
    d = semigroup_data([3, 4], 6)
    report(d)
    d = semigroup_data([4677, 5681, 5682, 5737, 5747], 52794)
    report(d)

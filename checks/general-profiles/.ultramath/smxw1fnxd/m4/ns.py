"""Exact numerical-semigroup invariants (integers only).

Conventions follow the problem statement:
  S subset N numerical semigroup, m=min(S\{0}), c=conductor,
  P=minimal generators, L=S cap [0,c), n=|P cap L|,
  q=ceil(c/m), rho=q*m-c,
  I_j=[j*m-rho,(j+1)*m-rho), X=Ap(S,m), X_j=X cap I_j,
  alpha_j=|X_j| (j<=q-1), alpha_q=|X_q \ P|, d_q=sum_{i=0}^q alpha_i,
  beta_{j,r}=# elements of X_j (X_q\P for j=q) that are exact r-sums of B=A\{m}
  (r minimal >=2), profile p_j=|P cap I_j|, W0=n|L|-q*d_q+rho,
  Phi_q(n)=-C(n,3)-sum_{r=4}^{q-1} C(n+r-2,r).
"""
from math import comb
from fractions import Fraction
from itertools import combinations_with_replacement


def apery_from_generators(gens):
    """Ap(S,m) as list w[0..m-1] with w[r] == r mod m, minimal in S."""
    gens = sorted(set(gens))
    m = gens[0]
    # Dijkstra on residues mod m
    INF = 10**18
    dist = [INF] * m
    dist[0] = 0
    import heapq
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d != dist[r]:
            continue
        for a in gens:
            nr = (r + a) % m
            nd = d + a
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    assert all(x < INF for x in dist), "gcd(gens) != 1"
    return dist


def semigroup_from_apery(w):
    m = len(w)
    return {x for x in range(0, max(w) + m + 1)
            if x >= w[x % m]}


def invariants_from_apery(w, gens=None):
    """Given Apéry list w (w[0]=0, w[r]==r mod m), compute everything.

    gens optional: explicit minimal generator list; otherwise computed.
    """
    m = len(w)
    assert w[0] == 0
    for r in range(m):
        assert w[r] % m == r
    # S membership up to c+m = max(w)+1
    maxw = max(w)
    c = maxw - m + 1
    if gens is None:
        nz = [x for x in w if x > 0]
        sums = set()
        for i, x in enumerate(nz):
            for y in nz[i:]:
                s = x + y
                if s <= maxw:
                    sums.add(s)
        P = sorted([m] + [x for x in nz if x not in sums])
    else:
        P = sorted(gens)
    Pset = set(P)
    q = (c + m - 1) // m
    rho = q * m - c

    def level(x):
        return (x + rho) // m

    def in_S(x):
        if x < 0:
            return False
        return x >= w[x % m]

    # L = S cap [0,c)
    L = [x for x in range(c) if in_S(x)]
    nL = len(L)
    X = sorted(w)
    levels_X = [level(x) for x in X]
    # sanity levels 0..q
    assert max(levels_X) == q
    assert min(levels_X) == 0
    alpha = [0] * (q + 1)
    for x in X:
        j = level(x)
        if j <= q - 1:
            alpha[j] += 1
        else:
            if x not in Pset:
                alpha[q] += 1
    # P levels
    p = [0] * (q + 1)
    for x in P:
        j = level(x)
        if j < q:
            p[j] += 1
        elif j == q:
            p[q] += 1
        else:
            raise AssertionError("primitive above I_q")
    n = sum(p[1:q])
    assert n == sum(1 for x in P if x < c)
    d_q = sum(alpha)
    Dq = [x for x in range(c, c + m) if in_S(x) and x not in Pset]
    assert len(Dq) == d_q, (len(Dq), d_q)

    # B = A \ {m} where A = P cap L
    A = [x for x in P if x < c]
    assert m in A
    B = [x for x in A if x != m]
    assert len(B) == n - 1

    # exact r-sum table beta[j][r]
    beta = [[0] * (q + 2) for _ in range(q + 2)]
    # classify elements of X_1..X_{q-1} and X_q\P (Apéry decomposables)
    targets = {}
    for x in X:
        if x != 0 and x not in Pset:
            targets[x] = level(x)
    # For each target determine minimal r such that x is sum of r elements of B.
    # r <= q (since level >= r). Compute exact r-sum sets iteratively.
    maxr = q
    sumset = {0}  # 0-fold
    # minimal number of summands from B for each value up to maxw; use DP BFS
    # Since B elements >=1, do DP over sums.
    limit = maxw
    INF = 10**9
    minrep = [INF] * (limit + 1)
    minrep[0] = 0
    # unbounded knapsack (order irrelevant because min only)
    Bs = sorted(B)
    # simple DP: minrep[s] = 1+min_{b<=s} minrep[s-b]
    for s in range(1, limit + 1):
        best = INF
        for b in Bs:
            if b > s:
                break
            if minrep[s - b] + 1 < best:
                best = minrep[s - b] + 1
        minrep[s] = best
    D = 0
    J = 0
    for x, j in targets.items():
        r = minrep[x]
        assert r <= q and r >= 2, (x, j, r)
        beta[j][r] += 1
        D += 1
        J += j
    # verify totals
    assert D == sum(beta[j][r] for j in range(q + 1) for r in range(q + 1))
    T = [0] * (q + 2)
    for r in range(q + 2):
        T[r] = sum(beta[j][r] for j in range(q + 1))
    # check sumset caps
    for r in range(2, q + 1):
        assert T[r] <= comb(n + r - 2, r), (r, T[r], comb(n + r - 2, r))
    # alpha consistency
    for j in range(1, q):
        assert alpha[j] == (p[j] + sum(beta[j][r] for r in range(2, q + 1))) - (1 if j == 1 else 0), (j, alpha[j])
    assert alpha[q] == sum(beta[q][r] for r in range(2, q + 1))
    W0 = n * nL - q * d_q + rho
    W = (n + p[q]) * nL - c
    Phi = -comb(n, 3) - sum(comb(n + r - 2, r) for r in range(4, q))
    Lp = sum((j - 1) * p[j] for j in range(1, q))
    # verify identity W0 = Phi + Delta + rho - n Lp with Delta from formula
    Delta = (n * (n - 1) * (q - 1)
             + sum((-q * T[r] + n * sum(sum(beta[j][r] for j in range(r, min(q, r + w - 1) + 1))
                                        for w in range(1, q - r + 1)))
                   for r in range(2, q + 1)) - Phi)
    assert W0 == Phi + Delta + rho - n * Lp, (W0, Phi + Delta + rho - n * Lp)
    # simplified identity with D,J
    assert W0 - Phi == n * (n - 1) * (q - 1) - Phi + rho - n * Lp + (n - 1) * q * D - n * J, \
        (W0 - Phi, n * (n - 1) * (q - 1) - Phi + rho - n * Lp + (n - 1) * q * D - n * J)
    return dict(
        m=m, c=c, q=q, rho=rho, P=P, p=p, n=n, nL=nL, L=L, alpha=alpha,
        d_q=d_q, D=D, J=J, beta=beta, T=T, W0=W0, W=W, Phi=Phi, Lp=Lp,
        gap=W0 - Phi, strong_gap=W0 - rho - Phi, Delta=Delta,
        w=w, B=B,
    )


def inv_from_generators(gens):
    gens = sorted(set(gens))
    # reduce to minimal generators: compute apery, then minimal P
    w = apery_from_generators(gens)
    res = invariants_from_apery(w)
    return res


def semigroup_generators_of_apery(w):
    return invariants_from_apery(w)["P"]


def closure_generators_with_conductor(gens, c):
    """U = <gens> U [c, inf). Return Apéry list."""
    gens = sorted(set(gens))
    m = gens[0] if gens[0] < c else None
    if m is None:
        m = min(gens)
    # Ap of U: shortest residue using generators plus all integers >= c
    # Standard: w[r] = min over g in gens and x in [c,c+?]? Easier run Dijkstra
    # with generators and then relax via any integer >=c? [c,inf) means from any
    # residue we can add any integer >=c; minimal in each residue is either via
    # gens or the least integer >=c in that residue.
    INF = 10**18
    w = [INF] * m
    w[0] = 0
    import heapq
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d != w[r]:
            continue
        for a in gens:
            nr = (r + a) % m
            nd = d + a
            if nd < w[nr]:
                w[nr] = nd
                heapq.heappush(pq, (nd, nr))
    # include [c,inf): for each residue r, least x>=c with x==r mod m
    for r in range(m):
        x = c + ((r - c) % m)
        if x < w[r]:
            w[r] = x
    # Now w may not be closed under addition if combination with [c,inf) helps:
    # Actually if w[r]>=c, then w[r]+a for any a finite: least residue >=c is
    # already <= w[r]? Since w[r] is least >=c in residue r, adding generator
    # may yield x>=c in nr, and least >=c in nr <=x. So no improvement.
    return w


def inv_from_gens_conductor(gens, c):
    w = closure_generators_with_conductor(gens, c)
    return invariants_from_apery(w)


if __name__ == "__main__":
    # quick tests
    tests = [
        ([3, 4], None),
        ([19, 26, 27], 90),
        ([22, 24, 27], 90),
        ([4677, 5681, 5682, 5737, 5747], 52794),
        ([5, 7], 24),
        ([14, 22, 23], 56),
    ]
    for g, cc in tests:
        r = inv_from_gens_conductor(g, cc) if cc else inv_from_generators(g)
        print(g, cc, {k: r[k] for k in ("m", "c", "q", "rho", "n", "nL", "d_q", "D", "J", "W0", "Phi", "gap", "strong_gap", "Lp", "p")})

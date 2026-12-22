"""Exact numerical-semigroup invariants (integer/Fraction arithmetic only).

Conventions (matching results/general-profiles.md):
  S numerical semigroup, m = multiplicity, c = conductor,
  q = ceil(c/m), rho = q*m - c in [0, m-1],
  P = primitive set (minimal generators),
  L = S cap [0,c), n = |P cap L|,
  I_j = [j*m-rho, (j+1)*m-rho), p_j = |P cap I_j| (1<=j<=q-1),
  p_q = |P cap I_q| (generators in the top band),
  X = Ap(S,m), X_j = X cap I_j (0<=j<=q-1),
  alpha_j = |X_j| (0<=j<=q-1), alpha_q = |X_q \\ P|,
  d_q = m - p_q = sum_{i=0}^q alpha_i,
  L_p = sum_{j=1}^{q-1} (j-1) p_j,
  W_0 = n |L| - q d_q + rho,  W = |P| |L| - c = W_0 + p_q (|L|-q).
"""
from math import comb


def ap_from_generators(gens, limit):
    """Return minimal element of <gens> (nonneg combos) in each residue mod gens[0],
    computed by DP up to limit (must be large enough, e.g. c+m)."""
    gens = sorted(set(gens))
    m = gens[0]
    inf = limit + 1
    dist = [inf] * m
    dist[0] = 0
    # Dijkstra-like relaxation (small sizes; Bellman-Ford style)
    changed = True
    while changed:
        changed = False
        for r in range(m):
            if dist[r] > limit:
                continue
            for g in gens[1:]:
                nr = (r + g) % m
                nv = dist[r] + g
                if nv < dist[nr] and nv <= limit:
                    dist[nr] = nv
                    changed = True
    return dist


def invariants_from_w(m, w):
    """w[0..m-1]: Apéry set w.r.t. m (w[r] == r mod m, w[0]=0, minimal)."""
    assert w[0] == 0 and len(w) == m
    for r in range(1, m):
        assert w[r] > 0 and w[r] % m == r, (m, r, w[r])
    # Apéry inequalities: w_i + w_j >= w_{(i+j) mod m}
    for i in range(1, m):
        for j in range(i, m):
            s = w[i] + w[j]
            r = (i + j) % m
            if r == 0:
                if s < m:
                    # 0 is w[0]; need w_i+w_j in S, always >= m for i,j>0? s could be <m only if impossible
                    pass
                continue
            if s < w[r]:
                raise AssertionError((m, i, j, s, r, w[r]))
    c = max(w) - m + 1
    q = -(-c // m)
    rho = q * m - c
    assert 0 <= rho < m and q >= 1
    # decomposable Apéry elements: w in X, w = x+y with x,y in S\{0}, x,y<w
    inS = set(w) | set(range(max(w) + 1, max(w) + m + 1))
    # simpler: compute sumset of X? w is decomposable iff exists a,b in S\{0} with a+b=w.
    # Since a,b <= w, and any element of S <= w is w_r + k*m (with < w).
    # Build membership for [0,max(w)]
    maxw = max(w)
    Sset = set()
    for r in range(m):
        v = w[r]
        while v <= maxw:
            Sset.add(v)
            v += m
    dec = [False] * m
    for r in range(1, m):
        v = w[r]
        # check decomposition v = a + b, a,b in S\{0}
        found = False
        for a in Sset:
            if a == 0 or a >= v:
                continue
            if v - a in Sset and v - a > 0:
                found = True
                break
        dec[r] = found
    P = [m] + [w[r] for r in range(1, m) if not dec[r]]
    n = 0
    pq = 0
    pj = [0] * (q - 1)
    for pp in P:
        if pp < c:
            n += 1
            lvl = (pp + rho) // m
            assert 1 <= lvl <= q - 1, (m, c, q, rho, pp, lvl)
            pj[lvl - 1] += 1
        else:
            pq += 1
    # |L| from Apéry levels
    alpha = [0] * (q + 1)
    for r in range(m):
        v = w[r]
        lvl = (v + rho) // m
        assert 0 <= lvl <= q, (m, c, q, rho, v, lvl)
        if lvl == q:
            if v in P:
                pass  # top primitive, not counted in alpha_q
            else:
                alpha[q] += 1
        else:
            alpha[lvl] += 1
    assert alpha[0] == 1
    L = sum((q - i) * alpha[i] for i in range(q))
    dq = sum(alpha)
    assert dq == m - pq, (m, c, q, n, pq, dq, alpha)
    # |L| also by direct count
    Ldirect = sum(1 for v in range(c) if v in Sset or True)  # placeholder
    Ldirect = 0
    for r in range(m):
        # count elements w[r] + k m < c
        v = w[r]
        if v < c:
            Ldirect += (c - 1 - v) // m + 1
    assert L == Ldirect, (L, Ldirect)
    W0 = n * L - q * dq + rho
    W0r = W0 - rho
    Lp = sum(j * pj[j] for j in range(q - 1))  # (level-1)*p_level
    W = len(P) * L - c
    g = c - L
    # beta_{j,r}: exact-length decomposable Apéry elements
    # For small use: B = P cap L minus {m}
    B = [pp for pp in P if pp < c and pp != m]
    # exact length r: minimal number of elements of B summing to x
    beta = {}
    # compute minimal length for Apéry elements by BFS over sums of B
    # (only needed small; do DP over sums up to maxw)
    minlen = {0: 0}
    # Dijkstra on sums
    import heapq
    pqh = [(0, 0)]
    while pqh:
        d, v = heapq.heappop(pqh)
        if d > minlen.get(v, 10**9):
            continue
        for b in B:
            nv = v + b
            if nv <= maxw and d + 1 < minlen.get(nv, 10**9):
                minlen[nv] = d + 1
                heapq.heappush(pqh, (d + 1, nv))
    for r in range(1, m):
        v = w[r]
        if dec[r]:
            ell = minlen.get(v)
            if ell is not None and ell >= 2:
                lvl = (v + rho) // m
                beta[(lvl, ell)] = beta.get((lvl, ell), 0) + 1
    return dict(m=m, c=c, q=q, rho=rho, n=n, pq=pq, L=L, g=g, W0=W0,
                W0r=W0r, Lp=Lp, W=W, P=sorted(P), p=tuple(pj), w=w,
                alpha=tuple(alpha), dq=dq, D=dq - n, beta=beta,
                B=sorted(B))


def invariants_from_gens(gens, c):
    """Semigroup <gens> union [c,infinity), check conductor exactly c."""
    gens = sorted(set(gens))
    m = gens[0]
    assert c % 1 == 0
    # represent all elements < c+m; check c-1 gap and c..c+m-1 in S
    # compute Apéry via Dijkstra on residues using gens
    limit = c + 2 * m
    dist = ap_from_generators(gens, limit)
    # elements >= c are automatically in S; so Apéry min in residue is min(dist[r], first >=c in residue)
    # but our gens closure already includes all nonneg combos; adding [c,inf) means
    # w[r] = min(dist[r], c + ((r - c) % m))
    w = []
    for r in range(m):
        cand = dist[r]
        if cand > limit:
            cand = 10**18
        cfill = c + ((r - c) % m)
        w.append(min(cand, cfill))
    assert w[0] == 0
    return invariants_from_w(m, w)


if __name__ == "__main__":
    # smokes
    for gens, c in [([88, 91, 98], 795), ([21, 23], 233), ([14, 36, 37], 98)]:
        z = invariants_from_gens(gens, c)
        print(gens, c, {k: z[k] for k in ["m", "c", "q", "rho", "n", "pq", "L", "g", "W0", "W0r", "Lp", "D", "W"]})

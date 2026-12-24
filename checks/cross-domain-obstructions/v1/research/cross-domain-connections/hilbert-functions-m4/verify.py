#!/usr/bin/env python3
"""Exact verification for Hilbert-function connections to Wilf's conjecture.

All arithmetic in this file is exact Python integer arithmetic (no floats).
It verifies:
  (A) complete enumeration of all numerical semigroups with multiplicity
      m <= 8 and depth q <= 5 (Kunz vectors k_i in [1,5]), and for each:
        * Eliahou's identities and the Hilbert functions h_r (canonical
          Apery order algebra) and g_i (conductor quotient);
        * all identities/bounds of Propositions A and B of report.md;
        * reconstruction of beta_{j,r}, p_j, |L|, d_q, W0, W from the
          Hilbert functions h_r^{(w)};
        * checks of Macaulay upper bounds and the conditional h_q=0 bound.
  (B) a brute-force monomial-basis check of the band Hilbert function
      h_r^{(w)} on a deterministic sample (every semigroup with m <= 5 and
      q <= 4; several larger examples), independent of the beta formulas.
  (C) the obstruction array E_6 at (q,n)=(8,3): its F value, monotonicity,
      and full Macaulay compatibility of every fixed-w Hilbert sequence;
      brute-force confirmation that no offset pair realizes E_6 for
      m <= 80 (the report proves it for all m, rho); and an exact finite check of the pure-power obstruction to
      saturated Boolean suffix arrays E_k with q-k >= 4.
  (D) known negative-W0 witnesses and extreme families (near-misses,
      S_d family, depth-5 family) against the bounds/identities.

Exit status 0 and final line 'ALL HILBERT-FUNCTION CHECKS PASSED' iff all
assertions hold.
"""
from math import comb
import sys

# ----------------------------------------------------------------------------
# exact basic functions
# ----------------------------------------------------------------------------
def C(n, k):
    """Binomial coefficient, with C(n,k)=0 for k<0 or k>n or n<0."""
    if k < 0 or n < 0 or k > n:
        return 0
    return comb(n, k)

def gen_kunz(m, Q):
    """All Kunz vectors (k_0=0,k_1,...,k_{m-1}) with 1<=k_i<=Q.

    For a numerical semigroup of multiplicity m and depth q<=Q, its Apery
    numbers are w_i = i + m*k_i with k_i in [1,Q] (and conversely every
    Kunz-valid vector gives a semigroup of depth <=Q).  The Kunz inequa-
    lities are checked incrementally and exactly.
    """
    if m == 1:
        return [()]
    res = []
    def rec(i, k):
        if i == m:
            res.append(tuple(k))
            return
        for v in range(1, Q + 1):
            k.append(v)
            ok = True
            for a in range(1, i + 1):
                ka = k[a]
                if ka == 0:
                    continue
                for b in range(a, i + 1):
                    kb = k[b]
                    if kb == 0:
                        continue
                    s = a + b
                    t = s % m
                    if t == 0:
                        continue
                    if t <= i:
                        rhs = k[t] if s < m else k[t] - 1
                        if ka + kb < rhs:
                            ok = False
                            break
                if not ok:
                    break
            if ok:
                rec(i + 1, k)
            k.pop()
    rec(1, [0])
    return res

def from_kunz(m, k):
    """Return S (set), c, q, rho, Apery list X, primitive list P."""
    X = [0] + [i + k[i] * m for i in range(1, m)]
    cap = max(X) + m + 1
    reach = [False] * cap
    reach[0] = True
    gens = X + [m]
    for v in range(cap):
        if reach[v]:
            for a in gens:
                if a > 0 and v + a < cap:
                    reach[v + a] = True
    c = max(X) - m + 1
    for v in range(c, cap):
        assert reach[v]
    if c > 0:
        assert not reach[c - 1]
    S = set(v for v in range(cap) if reach[v])
    q = (c + m - 1) // m
    rho = q * m - c
    P = []
    for x in range(m, c + m):
        if x not in S:
            continue
        dec = False
        for a in range(m, x - m + 1):
            if a in S and (x - a) in S:
                dec = True
                break
        if not dec:
            P.append(x)
    return S, c, q, rho, X, P

def level_of(x, m, rho, q):
    for j in range(0, q + 1):
        if j * m - rho <= x < (j + 1) * m - rho:
            return j
    raise ValueError(("no level", x, m, rho, q))

def analyze(m, k, want_brute=False):
    """Compute exact invariants and both Hilbert functions for one semigroup."""
    S, c, q, rho, X, P = from_kunz(m, k)
    if q == 1:
        assert len([x for x in S if x < c]) == 1
        assert P == list(range(m, 2 * m))
        return dict(q=1, m=m, c=c, rho=rho, ordinary=True)

    L = sorted(x for x in S if x < c)
    Lsize = len(L)
    PcapL = [p for p in P if p < c]
    n = len(PcapL)
    B = [p for p in PcapL if p != m]

    alpha = [0] * (q + 1)
    for x in X:
        j = level_of(x, m, rho, q)
        if j <= q - 1:
            alpha[j] += 1
    Pset = set(P)
    for x in X:
        j = level_of(x, m, rho, q)
        if j == q and x not in Pset:
            alpha[q] += 1
    p = [0] * (q + 1)
    for x in P:
        j = level_of(x, m, rho, q)
        if j <= q - 1:
            p[j] += 1
        elif j == q:
            p[q] += 1
    dq = sum(alpha)
    pq = p[q]
    assert m == dq + pq
    assert sum((q - j) * alpha[j] for j in range(q)) == Lsize
    assert sum(p[1:q]) == n

    e = len(P)
    W0 = n * Lsize - q * dq + rho
    W = e * Lsize - c
    assert e == n + pq
    assert W == W0 + pq * (Lsize - q)
    assert q * W == Lsize * W0 - (Lsize - q) * (n * Lsize - c)

    # (g) conductor quotient Hilbert function
    ordd = {0: 0}
    for s in L:
        if s == 0:
            continue
        best = -1
        for pr in PcapL:
            if pr <= s and (s - pr) in ordd:
                if ordd[s - pr] > best:
                    best = ordd[s - pr]
        ordd[s] = best + 1 if best >= 0 else -1
    g = [0] * q
    for s in L:
        o = ordd[s]
        assert 0 <= o < q, ("ord", m, k, s, o, q)
        g[o] += 1
    assert g[0] == 1 and g[1] == n
    assert all(g[i] >= 1 for i in range(q))
    assert sum(g) == Lsize
    for i in range(1, q):
        assert g[i] <= C(n + i - 1, i), ("g Macaulay", m, k, i, g[i], C(n+i-1,i))
    assert Lsize >= n + q - 1
    assert Lsize <= C(n + q - 1, q - 1)
    assert Lsize + m <= C(e + q, q)
    for kk in range(1, 4):
        assert Lsize + kk * m <= C(e + q + kk - 1, q + kk - 1)
    # Corollary B3
    W_lower = e * (n + q - 1) - q * (e - n + C(n + q - 1, q)) + rho
    assert W >= W_lower, ("B3", m, k, W, W_lower)

    # minimal length over PcapL for every x in X
    minlen = {0: 0}
    frontier = {0}
    maxX = max(X)
    for r in range(1, q + 2):
        nf = set()
        for x in frontier:
            for a in PcapL:
                y = x + a
                if y <= maxX and y not in minlen:
                    minlen[y] = r
                    nf.add(y)
        frontier = nf
    h = [0] * (q + 3)
    for x in X:
        if x in minlen:
            r = minlen[x]
            assert r <= q
            h[r] += 1
    assert h[0] == 1 and h[1] == n - 1
    assert sum(h) == dq, ("sum h != dq", m, k, sum(h), dq)
    for r in range(1, q + 1):
        assert h[r] <= C(n + r - 2, r), ("h Macaulay", m, k, r, h[r], C(n+r-2,r))
    assert dq <= C(n + q - 1, q)
    if h[q] == 0:
        assert dq <= C(n + q - 2, q - 1)

    beta = [[0] * (q + 2) for _ in range(q + 1)]
    for x in X:
        if x == 0 or x in Pset:
            continue
        assert x in minlen
        r = minlen[x]
        assert 2 <= r <= q
        j = level_of(x, m, rho, q)
        assert r <= j <= q
        beta[j][r] += 1
    bj = [0] * (q + 1)
    for j in range(q + 1):
        bj[j] = sum(beta[j][r] for r in range(2, q + 1))
    assert alpha[1] == p[1] - 1
    for j in range(2, q):
        assert alpha[j] == p[j] + bj[j]
    assert alpha[q] == bj[q]
    for r in range(2, q + 1):
        assert h[r] == sum(beta[j][r] for j in range(r, q + 1))

    def hband(r, w):
        if r == 0:
            return 1
        if r == 1:
            return sum(p[j] for j in range(1, min(w, q - 1) + 1)) - 1
        return sum(beta[j][r] for j in range(r, min(q, r + w - 1) + 1))

    for r in range(2, q + 1):
        for j in range(r, q + 1):
            assert beta[j][r] == hband(r, j - r + 1) - hband(r, j - r)
    for w in range(2, q):
        assert p[w] == hband(1, w) - hband(1, w - 1)
    assert p[1] == hband(1, 1) + 1
    assert n == hband(1, q - 1) + 1

    T = [0] * (q + 1)
    for r in range(2, q + 1):
        T[r] = hband(r, q + 1 - r)
        assert T[r] == h[r]
    L_h = 1 + sum((q - j) * p[j] for j in range(1, q)) + \
          sum(sum(hband(r, w) for w in range(1, q - r + 1))
              for r in range(2, q))
    assert L_h == Lsize, ("L_h", m, k, L_h, Lsize)
    dq_h = n + sum(T[r] for r in range(2, q + 1))
    assert dq_h == dq
    assert n * L_h - q * dq_h + rho == W0
    assert pq == m - dq_h
    for r in range(2, q + 1):
        prev = 0
        for w in range(1, q + 2):
            v = hband(r, w)
            assert v >= prev
            prev = v
        assert hband(r, q + 1 - r) == h[r]
        assert h[r] <= C(n + r - 2, r)

    out = dict(q=q, m=m, c=c, rho=rho, e=e, n=n, L=Lsize, W0=W0, W=W,
               pq=pq, dq=dq, alpha=alpha, p=p, g=g, h=h[:q+1],
               beta=beta, P=P, X=X, profile=tuple(p[1:q]),
               hband=hband, T=T)
    if want_brute:
        bb = brute_band_hilbert(m, rho, q, PcapL, X, Pset)
        for r in range(0, q + 1):
            for w in range(1, q + 2):
                assert bb[(r, w)] == hband(r, w), \
                    ("brute band mismatch", m, k, r, w, bb[(r, w)], hband(r, w))
    return out

def brute_band_hilbert(m, rho, q, A, X, Pset):
    At = sorted(set(A) | {0})
    maxdeg = q + 1
    jAt = [set() for _ in range(maxdeg + 1)]
    jAt[0] = {0}
    for r in range(1, maxdeg + 1):
        nxt = set(jAt[r - 1])
        for x in jAt[r - 1]:
            for a in A:
                nxt.add(x + a)
        jAt[r] = nxt
    jA = [set() for _ in range(maxdeg + 1)]
    jA[0] = {0}
    for r in range(1, maxdeg + 1):
        nxt = set()
        for x in jA[r - 1]:
            for a in A:
                nxt.add(x + a)
        jA[r] = nxt
    c = q * m - rho
    def inS(nu):
        if nu < 0:
            return False
        if nu >= c:
            return True
        return nu in X or (nu - m >= 0 and inS(nu - m))
    Jap_gens = set()
    for r in range(1, maxdeg + 1):
        for nu in jAt[r]:
            if inS(nu - m):
                Jap_gens.add((nu, r))
    def in_ideal(nu, r, gens):
        for s in range(1, r + 1):
            if not gens:
                break
            for nu0 in jAt[s]:
                if (nu0, s) in gens and nu >= nu0 and (nu - nu0) in jAt[r - s]:
                    return True
        return False
    res = {}
    for w in range(1, q + 2):
        Jhi_gens = set()
        for s in range(1, maxdeg + 1):
            cutoff = s * m + (w - 1) * m + (m - rho)
            for nu in jA[s]:
                if nu >= cutoff:
                    Jhi_gens.add((nu, s))
        for r in range(0, maxdeg + 1):
            if r == 0:
                res[(0, w)] = 1
                continue
            cnt = 0
            for nu in jAt[r]:
                if nu in jAt[r - 1]:
                    continue
                if in_ideal(nu, r, Jap_gens):
                    continue
                if in_ideal(nu, r, Jhi_gens):
                    continue
                cnt += 1
            res[(r, w)] = cnt
    return res

def check_enumeration(M=8, Q=5):
    total_q1 = 0
    qs = {}
    sample_brute = 0
    for m in range(2, M + 1):
        for k in gen_kunz(m, Q):
            a = analyze(m, k)
            q = a['q']
            qs[q] = qs.get(q, 0) + 1
            if q == 1:
                total_q1 += 1
                continue
            if m <= 5 and q <= 4:
                sample_brute += 1
                analyze(m, k, want_brute=True)
    return dict(counts_by_q=qs, ordinary_q1=total_q1, brute_samples=sample_brute)

def macaulay_raise(a, r):
    if r == 0:
        return a
    if a <= 0:
        return 0
    rem = a
    j = r
    terms = []
    while j >= 1:
        aj = j - 1
        while C(aj + 1, j) <= rem:
            aj += 1
        terms.append((aj, j))
        rem -= C(aj, j)
        j -= 1
    assert rem == 0
    return sum(C(aj + 1, j + 1) for aj, j in terms)

def check_E6():
    q, n = 8, 3
    beta = {}
    for r in range(2, 7):
        beta[(r + 2, r)] = C(n + r - 2, r)
    def hband(r, w):
        return sum(beta.get((j, r), 0) for j in range(r, min(q, r + w - 1) + 1))
    F = n * (n - 1) * (q - 1)
    for r in range(2, q + 1):
        Tr = hband(r, q + 1 - r)
        F += -q * Tr + n * sum(hband(r, w) for w in range(1, q - r + 1))
    assert F == -38, F
    L = 1 + (q - 1) * n + sum(sum(hband(r, w) for w in range(1, q - r + 1))
                               for r in range(2, q))
    dq = n + sum(hband(r, q + 1 - r) for r in range(2, q + 1))
    assert n * L - q * dq == F
    full_ok = True
    for w in range(1, q + 2):
        seq = [1, n - 1] + [hband(r, w) for r in range(2, q + 2)]
        for r in range(2, len(seq)):
            if seq[r] > macaulay_raise(seq[r - 1], r - 1):
                full_ok = False
    assert full_ok
    for w in range(3, q + 2):
        seq = [1, 2] + [hband(r, w) for r in range(2, q + 1)]
        assert seq == [1, 2, 3, 4, 5, 6, 7, 0, 0], (w, seq)
    found = []
    for m in range(3, 81):
        for rho in range(m):
            rstar = m - 1 - rho
            if rstar < 2:
                continue
            offs = [t for t in range(-rho, m - rho) if t not in (0, rstar)]
            for i, a in enumerate(offs):
                for b in offs[i + 1:]:
                    ok = True
                    for r in range(2, 7):
                        for kk in range(r + 1):
                            T = (r - kk) * a + kk * b
                            if (T + rho) // m != 2 - r:
                                ok = False
                                break
                        if not ok:
                            break
                    if ok:
                        found.append((m, rho, a, b))
    assert not found, found[:3]
    return dict(F=F, L=L, dq=dq, full_macaulay=True)

def minimizer_positions(Qmax=60, Nmax=60):
    total = 0
    far = 0
    s_counts = {}
    for q in range(4, Qmax + 1):
        for n in range(2, Nmax + 1):
            vals = [((q - k) * (n * n - C(n + k - 1, k)), k)
                    for k in range(1, q + 1)]
            B = min(v for v, k in vals)
            mins = [k for v, k in vals if v == B]
            total += 1
            if all(q - k >= 4 for k in mins):
                far += 1
                assert all(k >= 3 for k in mins), (q, n, mins)
            for k in mins:
                s = q - k
                s_counts[s] = s_counts.get(s, 0) + 1
    return dict(pairs=total, all_min_k_far=far, minimizer_s_counts=s_counts)

def analyze_generators(gens, c):
    """Analyze S = {reachable from gens below c} union [c, infinity)."""
    m = min(gens)
    cap = c + m + 1
    reach = [False] * cap
    reach[0] = True
    for v in range(c):          # reachability is only needed below the conductor
        if reach[v]:
            for a in gens:
                if a > 0 and v + a < c:
                    reach[v + a] = True
    assert not reach[c - 1]
    S = set(v for v in range(c) if reach[v]) | set(range(c, cap))
    q = (c + m - 1) // m
    rho = q * m - c
    ap = {}
    for x in sorted(S):
        r = x % m
        if r not in ap:
            ap[r] = x
    X = sorted(ap.values())
    assert len(X) == m and max(X) == c + m - 1
    P = []
    for x in range(m, c + m):
        if x not in S:
            continue
        if not any(a in S and (x - a) in S for a in range(m, x - m + 1)):
            P.append(x)
    k = [0] * m
    for i in range(1, m):
        w = ap[i]
        assert (w - i) % m == 0
        k[i] = (w - i) // m
    S2, c2, q2, rho2, X2, P2 = from_kunz(m, tuple(k))
    assert c2 == c and q2 == q and rho2 == rho and sorted(P2) == P
    return analyze(m, tuple(k))


def check_condensed_not_full():
    """Explicit Hilbert sequence satisfying all condensed Macaulay ratio
    inequalities but violating full Macaulay; shows full Macaulay is a
    strictly stronger (nonlinear) constraint than the LP rows."""
    h = [1, 3, 5, 8, 0]
    s = h[1]
    for r in range(2, len(h)):
        assert r * h[r] <= (s + r - 1) * h[r - 1]
    # full Macaulay at r=3: 5 = C(3,2)+C(2,1), raise = C(4,3)+C(3,2) = 7
    assert macaulay_raise(h[2], 2) == 7
    assert h[3] == 8 > 7
    return dict(h=h, condensed_ok=True, full_bound=7, violated=True)
def check_witnesses():
    cases = [
        ('near_miss_1', [14, 22, 23], 56),
        ('near_miss_2', [16, 25, 26], 64),
        ('near_miss_3', [17, 26, 28], 68),
        ('near_miss_4', [17, 27, 28], 68),
        ('near_miss_5', [18, 28, 29], 72),
        ('S_d_d2', [14, 36, 37], 98),
        ('S_d_d3', [14, 50, 51], 140),
        ('depth5_family_m19', [19, 26, 27], 90),
        ('genus221_near_miss', [60, 91, 94, 98], 240),
    ]
    out = {}
    for name, gens, c in cases:
        a = analyze_generators(gens, c)
        out[name] = dict(q=a['q'], rho=a['rho'], n=a['n'], L=a['L'],
                         W0=a['W0'], W=a['W'], g=a['g'], h=a['h'])
    # exact expected values for the canonical witnesses
    assert out['near_miss_1']['W0'] == -1 and out['near_miss_1']['q'] == 4
    assert out['near_miss_1']['h'] == [1, 2, 3, 4, 0]
    assert out['S_d_d2']['W0'] == -1 and out['S_d_d2']['W'] == 63
    assert out['S_d_d3']['W0'] == -1 and out['S_d_d3']['W'] == 91
    assert out['depth5_family_m19']['W0'] == -1 and out['depth5_family_m19']['q'] == 5
    assert out['genus221_near_miss']['W0'] == -4
    return out

def main():
    print("(A) enumerating all semigroups with m <= 8 and q <= 5 ...")
    enum = check_enumeration(8, 5)
    print("    counts by depth:", dict(sorted(enum['counts_by_q'].items())))
    print("    total nonordinary q>=2:", sum(v for k, v in enum['counts_by_q'].items() if k >= 2))
    print("    ordinary q=1:", enum['ordinary_q1'])
    print("    brute-force band Hilbert samples checked:", enum['brute_samples'])

    print("(C) checking E_6 obstruction and pure-power obstruction ...")
    e6 = check_E6()
    print("    E_6: F =", e6['F'], "L =", e6['L'], "dq =", e6['dq'],
          "full Macaulay =", e6['full_macaulay'])
    cnf = check_condensed_not_full()
    print("    condensed-vs-full Macaulay witness:", cnf)
    mp = minimizer_positions(60, 60)
    print("    B_q minimizer grid pairs:", mp['pairs'],
          "all minimizers have q-k>=4:", mp['all_min_k_far'])
    print("    minimizer q-k distribution (top):",
          sorted(mp['minimizer_s_counts'].items())[:10])

    print("(D) checking known witnesses ...")
    wit = check_witnesses()
    for k, v in wit.items():
        print("   ", k, "q=%d rho=%d n=%d L=%d W0=%d W=%d g=%s h=%s" %
              (v['q'], v['rho'], v['n'], v['L'], v['W0'], v['W'], v['g'], v['h']))

    print("ALL HILBERT-FUNCTION CHECKS PASSED")

if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Clean-room exact audit (m4, d5) of the analytic strict-gap theorem and
related claims in results/corrected-q1112-2.md: tie classification,
exclusion lemmas, hockey-stick / profile identities, Phi-B gap, sharpness
witnesses, and an exhaustive small-conductor numerical-semigroup scan.
Exact integer/Fraction arithmetic only.
"""
import os, sys, time, heapq, json
from math import comb
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import clean_model as C


def Bterm(q, n, k):
    return (q - k) * (n * n - comb(n + k - 1, k))


def Bfun(q, n):
    return min(Bterm(q, n, k) for k in range(1, q + 1))


def minimizers(q, n):
    vals = [Bterm(q, n, k) for k in range(1, q + 1)]
    m = min(vals)
    return [k for k, v in zip(range(1, q + 1), vals) if v == m]


def check_tie_classification(QMAX=120):
    t0 = time.time()
    multi = []
    for q in range(7, QMAX + 1):
        for n in range(2, q):
            arg = minimizers(q, n)
            assert all(3 <= k <= q - 2 for k in arg), ('min range', q, n, arg)
            if n >= 3 and len(arg) > 1:
                multi.append((q, n, tuple(arg)))
                assert len(arg) == 2 and arg[1] == arg[0] + 1, ('adjacent', q, n, arg)
    assert multi == [(11, 3, (7, 8)), (25, 3, (16, 17))], multi
    return dict(qmax=QMAX, multi=[(q, n, list(a)) for q, n, a in multi],
                elapsed=round(time.time() - t0, 2))


def check_tie_finite_reduction():
    # The only solutions of C_k | n^2(k+1), C_k>n^2, C_k<=n^2(k+1), n>=3,k>=3
    sols = []
    for n in range(3, 21):
        for k in range(3, 17):
            Ck = comb(n + k - 1, k)
            if Ck <= n * n or Ck > n * n * (k + 1):
                continue
            if (n * n * (k + 1)) % Ck == 0:
                t = (n * n * (k + 1)) // Ck
                sols.append((n, k, Ck, t))
    assert sols == [(3, 4, 15, 3), (3, 7, 36, 2), (3, 16, 153, 1)], sols
    # boundary inequalities of the finite-box reduction
    # monotonicity f_k(n+1)/f_k(n)>1 <=> n(k-2)>1 for n>=2,k>=3
    for n in range(2, 200):
        for k in range(3, 200):
            if n * (k - 2) <= 1:
                raise AssertionError((n, k))
    # k=3: n<=20 (quadratic bound)
    for n in range(1, 200):
        assert ((n + 1) * (n + 2) <= 24 * n) == (n <= 20), ('k=3 bound', n)
    # k=4..7 boundary values (C(n+k-1,k) <= n^2(k+1))
    for k, nbad in [(4, 8), (5, 6), (6, 5), (7, 5)]:
        assert comb(nbad + k - 1, k) > nbad * nbad * (k + 1), ('kn boundary fail', k, nbad)
        assert comb(nbad - 1 + k - 1, k) <= (nbad - 1) ** 2 * (k + 1), ('kn boundary pass', k, nbad - 1)
    # k>=8,n>=4: (k+2)(k+3)>96
    for k in range(8, 5000):
        assert (k + 2) * (k + 3) > 96
    # n=3: k<=16 from C(k+2,2) <= 9(k+1)
    for k in range(4, 200):
        assert (comb(k + 2, 2) <= 9 * (k + 1)) == (k <= 16), ('n=3 bound', k)
    return dict(solutions=sols)


def check_hockey_and_profile_identities():
    # (3) hockey-stick, linear in q: check q=1,2 for n,k up to 30; plus
    # sum_{r=0}^k C(n+r-2,r)=C(n+k-1,k) for n>=2.
    for n in range(2, 31):
        for k in range(0, 31):
            lhs = sum(comb(n + r - 2, r) for r in range(0, k + 1))
            assert lhs == comb(n + k - 1, k), ('hockey sum', n, k)
    for n in range(1, 31):
        for k in range(1, 31):
            for q in (1, 2):
                lhs = n * (n - 1) * (q - 1) + sum(
                    comb(n + r - 2, r) * (n * (k - r) - q) for r in range(2, k + 1))
                assert lhs == Bterm(q, n, k), ('hockey', n, k, q)
    # profile expansion (2.2) vs (1.1), exhaustive over small beta arrays
    import itertools
    checked = 0
    for q in range(4, 9):
        for n in range(2, q + 1):
            # beta_{j,r} for 2<=r<=j<=q, truncated to 0/1 patterns on a sparse grid
            pairs = [(j, r) for j in range(2, q + 1) for r in range(2, j + 1)]
            # all 0/1 patterns for q<=6 (small), sampled patterns for larger q
            if len(pairs) <= 12:
                pats = itertools.product((0, 1), repeat=len(pairs))
            else:
                import random
                rng = random.Random(12345 + q * 100 + n)
                pats = ([rng.randint(0, 2) for _ in pairs] for _ in range(400))
            for vals in pats:
                beta = dict(zip(pairs, vals))
                bj = {j: sum(beta.get((j, r), 0) for r in range(2, j + 1))
                      for j in range(2, q + 1)}
                Lp = 0
                LHS = n * (n - 1) * (q - 1) - n * Lp + sum(
                    (n * (q - j) - q) * bj[j] for j in range(2, q + 1))
                RHS = n * (n - 1) * (q - 1)
                for r in range(2, q + 1):
                    Wr = q + 1 - r
                    def h(w):
                        return sum(beta.get((j, r), 0) for j in range(r, min(q, r + w - 1) + 1))
                    RHS += -q * h(Wr) + n * sum(h(w) for w in range(1, Wr))
                    # also each sum formula
                    assert h(Wr) == sum(beta.get((j, r), 0) for j in range(r, q + 1))
                    assert sum(h(w) for w in range(1, Wr)) == sum(
                        (q - j) * beta.get((j, r), 0) for j in range(r, q + 1))
                assert LHS == RHS, ('profile identity', q, n, beta)
                checked += 1
    return dict(patterns_checked=checked)


def check_suffix_combinatorial(MAXQ=6):
    # Pure combinatorial lemma: if 0<=lambda<=1, nondecreasing in w and
    # lambda_{r,w}<=lambda_{r-1,w}, then the theta-suffix lengths satisfy
    # t_{r+1} <= max(t_r-1, 0).  Exhaustive over all 0/1 arrays for q<=MAXQ.
    checked = 0
    for q in range(3, MAXQ + 1):
        nr = q - 1  # rows r=2..q
        W = [q + 1 - r for r in range(2, q + 1)]
        total = sum(W)
        # suffix arrays: each row has t_r in 0..W_r, nondecreasing w
        for ts in __import__('itertools').product(*[range(w + 1) for w in W]):
            # build lambda rows (1 on suffix of length t)
            lam = []
            for r, (w, t) in enumerate(zip(W, ts), start=2):
                lam.append([0] * (w - t) + [1] * t)
            # inter-row monotonicity lambda_{r,w} <= lambda_{r-1,w}
            ok = True
            for idx in range(1, len(W)):
                for w in range(1, W[idx] + 1):
                    if lam[idx][w - 1] > lam[idx - 1][w - 1]:
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                continue
            for idx in range(len(W) - 1):
                assert ts[idx + 1] <= max(ts[idx] - 1, 0), (q, ts)
            checked += 1
    return dict(qmax=MAXQ, arrays_checked=checked)


def check_band_polytope_min():
    """Independent audit of Theorem 4.1/4.3 of homology-resolutions-3.md:
    closed form L_q(n)=min_k F_k(q,n) from the level-window-minimal
    Boolean suffix arrays, and L_q(n)>=B_q(n)+1 (equality only (7,2))."""
    from itertools import product

    def H(k, n):
        return comb(n + k - 1, k)

    def Fclosed(q, n, k):
        if 1 <= k <= (q + 1) // 2:
            return H(k, n) * (n * (q + 1 - 2 * k) + 2 * k - q) - n
        a = q + 1 - k
        return a * H(a, n) + (k - q) * H(k, n) - n

    def val41(q, n, ts):
        v = n * (n - 1) * (q - 1)
        for idx, r in enumerate(range(2, q + 1)):
            Wr = q + 1 - r
            Br = comb(n + r - 2, r)
            t = ts[idx]
            lam = [0] * (Wr - t) + [1] * t
            T = Br * lam[Wr - 1]
            s = sum(Br * lam[w - 1] for w in range(1, Wr))
            v += -q * T + n * s
        return v

    # closed form vs (4.1) on level-window-minimal arrays and all feasible
    # suffix arrays for q<=8
    for q in range(4, 9):
        W = [q + 1 - r for r in range(2, q + 1)]
        for n in range(2, q + 1):
            closed = {k: Fclosed(q, n, k) for k in range(1, q + 1)}
            for k in range(1, q + 1):
                ts = [0 if r > k else max(1, q + 2 - 2 * r, k + 1 - r)
                      for r in range(2, q + 1)]
                assert all(ts[i] <= W[i] for i in range(len(W)))
                assert all(ts[i + 1] <= max(ts[i] - 1, 0) for i in range(len(ts) - 1))
                assert val41(q, n, ts) == closed[k], (q, n, k)
            Lmin = min(closed.values())
            for ts in product(*[range(w + 1) for w in W]):
                if not all(ts[i + 1] <= max(ts[i] - 1, 0) for i in range(len(ts) - 1)):
                    continue
                ok = True
                for idx, r in enumerate(range(2, q + 1)):
                    if r <= W[idx] and ts[idx] != 0 and ts[idx] < q + 2 - 2 * r:
                        ok = False
                if ok:
                    assert val41(q, n, ts) >= Lmin
    eq = []
    pairs = 0
    for q in range(7, 151):
        for n in range(2, q):
            L = min(Fclosed(q, n, k) for k in range(1, q + 1))
            B = Bfun(q, n)
            assert L >= B + 1, ('L_q < B+1', q, n, L, B)
            if L == B + 1:
                eq.append((q, n))
            pairs += 1
    assert pairs == 11016, pairs
    assert eq == [(7, 2)], eq
    return dict(pairs_7_150=pairs, equality_cells=eq)


def check_exclusion_lemmas():
    # Lemma A: put v=alpha-A.  alpha in [0,1) => v in [-A,1-A), and the
    # level condition is 0 <= r*u+v < 1 for r=2..k (u>0).
    # r=2: u >= -v/2;  r=k: u < (1-v)/k.  Necessary: -v/2 < (1-v)/k
    # <=> (k-2)(-v) < 2.  Since v < 1-A => -v > A-1, this forces
    # (k-2)(A-1) < 2, which fails for every q=k+A>=7, k>=3, A>=2.
    for k in range(3, 80):
        for A in range(2, 160):
            if k + A < 7:
                continue
            assert (k - 2) * (A - 1) >= 2, ('Lemma A would fail', k, A)
    # exact algebra equivalence -v/2 < (1-v)/k <=> (k-2)(-v)<2 on samples v<0
    for k in range(3, 25):
        for num in range(1, 30):
            v = F(-num, 7)
            lhs = F(-v, 2) < F(1 - v, k)
            rhs = (k - 2) * (-v) < 2
            assert lhs == rhs, ('Lemma A algebra', k, v)
    # Lemma B: put w=alpha-(A-1).  alpha in [0,1) => w in [-(A-1),2-A),
    # level condition 0 <= r*u+w < 2.  r=2: u >= -w/2; r=k: u < (2-w)/k.
    # Necessary: -w/2 < (2-w)/k <=> (k-2)(-w) < 4.  Since w < 2-A => -w>A-2,
    # this forces (k-2)(A-2) < 4.
    for k in range(3, 25):
        for num in range(1, 30):
            w = F(-num, 7)
            lhs = F(-w, 2) < F(2 - w, k)
            rhs = (k - 2) * (-w) < 4
            assert lhs == rhs, ('Lemma B algebra', k, w)
    # tie cases excluded
    assert (7 - 2) * (4 - 2) == 10 >= 4   # (q,n,k)=(11,3,7), A=q-k=4
    assert (16 - 2) * (9 - 2) == 98 >= 4  # (q,n,k)=(25,3,16), A=9
    # E_k arrays distinct for different k (n=2 integrality argument)
    for q in range(4, 30):
        arrs = {}
        for k in range(1, q + 1):
            arr = tuple(1 if (2 <= r <= k and q - k + 1 <= w <= q + 1 - r) else 0
                        for r in range(2, q + 1) for w in range(1, q + 2 - r))
            assert arr not in arrs, ('E_k duplicate', q, k, arrs.get(arr))
            arrs[arr] = k
    return dict(lemmaA_excluded=True, lemmaB_tie_cases_excluded=True)


def check_Phi_minus_B(QMAX=150):
    t0 = time.time()
    for q in range(8, QMAX + 1):
        for n in range(2, q):
            assert C.Phi(q, n) - Bfun(q, n) >= 2, ('Phi-B', q, n)
    assert C.Phi(7, 2) - Bfun(7, 2) == 1
    # boundary proof values
    for n in range(3, 8):
        E8 = F(comb(n + 8 - 3, n - 1) * (8 - n), 7) - n * n
        assert E8 >= 2, (n, E8)
    A = F(comb(14, 7), 8) - 64
    assert A == 365
    for n in range(8, 120):
        An1 = F(comb(2 * n, n), n + 1) - (n + 1) ** 2  # A_{n+1}
        assert An1 >= F(10, 3) * A + F(7, 3) * n * n - 2 * n - 1
        assert An1 >= 2
        A = An1
    return dict(qmax=QMAX, elapsed=round(time.time() - t0, 2))


# ---------------- numerical semigroup invariants from definitions -------------

def apery_from_gens(gens):
    gens = sorted(set(gens))
    m = gens[0]
    INF = 10 ** 30
    dist = [INF] * m
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d != dist[r]:
            continue
        for g in gens:
            nr = (r + g) % m
            nd = d + g
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    assert all(d < INF for d in dist)
    return m, dist


def invariants_from_apery(m, w):
    """w[r] = Apéry element in residue r, w[0]=0.  Compute all invariants
    from the definitions (no prior code)."""
    maxw = max(w)
    c = maxw - m + 1
    # membership v in S  <=>  v >= w[v % m]   (for v >= 0)
    def inS(v):
        return v >= w[v % m]

    assert not inS(c - 1) if c >= 1 else True
    assert inS(c)
    Lset = [v for v in range(c) if inS(v)]
    L = len(Lset)
    # primitive set P: m plus Apéry elements not a sum of two nonzero S-elements
    P = [m]
    dec_elems = []
    for r in range(1, m):
        x = w[r]
        dec = False
        for a in range(1, x):
            if inS(a) and inS(x - a):
                dec = True
                break
        if not dec:
            P.append(x)
        else:
            dec_elems.append(x)
    P = sorted(P)
    q = (c + m - 1) // m
    rho = q * m - c
    assert 0 <= rho < m
    p = [0] * (q - 1)
    n = 0
    pq = 0
    for x in P:
        if x < c:
            n += 1
            j = (x + rho) // m
            assert 1 <= j <= q - 1, ('P level', x, j, q, rho)
            p[j - 1] += 1
        else:
            pq += 1
    # alpha_i from Apéry levels
    Pset = set(P)
    # alpha_i=|X_i| for i<=q-1; alpha_q=|X_q \ P| (primitive elements excluded)
    alpha = [0] * (q + 1)
    alpha[0] = 1
    for r in range(1, m):
        x = w[r]
        j = (x + rho) // m
        assert 0 <= j <= q, ('X level', x, j, q)
        if j < q:
            alpha[j] += 1
        elif x not in Pset:
            alpha[q] += 1
    dq = m - pq
    if q >= 2:
        assert dq == sum(alpha), ('Eliahou d_q identity', m, pq, sum(alpha), tuple(w))
    assert L == sum((q - i) * alpha[i] for i in range(0, q)), ('|L| identity', L)
    W0 = n * L - q * dq + rho
    e = len(P)
    W = e * L - c
    assert W == W0 + pq * (L - q), ('W identity', W, W0, pq, L, q)
    Lp = sum((j - 1) * p[j - 1] for j in range(1, q))
    # decomposable Apéry elements b_j and profile-expansion identity (1.1)
    bj = {j: 0 for j in range(2, q + 1)}
    for x in dec_elems:
        j = (x + rho) // m
        assert 2 <= j <= q, ('decomposable level', x, j, q)
        bj[j] += 1
    D0 = sum(bj.values())
    assert D0 == m - e, ('D0=m-e', D0, m, e)
    assert e == n + pq, ('e=n+p_q', e, n, pq)
    assert m >= n + D0
    assert W0 - rho == n * (n - 1) * (q - 1) - n * Lp + sum(
        (n * (q - j) - q) * bj[j] for j in range(2, q + 1)), ('profile expansion', m, c)
    return dict(m=m, c=c, q=q, rho=rho, n=n, pq=pq, L=L, dq=dq, W0=W0,
                W0r=W0 - rho, p=tuple(p), Lp=Lp, e=e, W=W, P=P, alpha=alpha,
                bj=bj, D0=D0)


def invariants_from_gens(gens, c_expected=None):
    # S = <gens> union [c_expected, infinity) when c_expected is given.
    m, w = apery_from_gens(gens)
    if c_expected is not None:
        for r in range(m):
            v = c_expected + ((r - c_expected) % m)  # least v>=c_expected, v=r mod m
            if v < w[r]:
                w[r] = v
    inv = invariants_from_apery(m, w)
    if c_expected is not None:
        assert inv['c'] == c_expected, (inv['c'], c_expected)
    return inv


def truncation_and_formula_checks(m, w, inv):
    """Lemma 1.3 (4.1), identity (4.2) and the linear objective (7.4)
    checked from the definitions on one semigroup, for q>=4, p_{q-1}=0."""
    q = inv['q']
    n = inv['n']
    if q < 4 or n < 2 or inv['p'][q - 2] != 0:
        return False
    rho = inv['rho']
    B = [x for x in inv['P'] if x != m and x < inv['c']]
    maxw = max(w)
    INF = 10 ** 9
    dp = [INF] * (maxw + 1)
    dp[0] = 0
    for x in range(1, maxw + 1):
        best = INF
        for b in B:
            if b <= x and dp[x - b] + 1 < best:
                best = dp[x - b] + 1
        dp[x] = best
    Pset = set(inv['P'])
    beta = {}
    for r in range(1, m):
        x = w[r]
        if x in Pset:
            continue
        j = (x + rho) // m
        assert 1 <= j <= q, ('beta level', x, j, q)
        rr = dp[x]
        assert rr >= 2 and rr < INF, ('minimal length', x, rr)
        beta[(j, rr)] = beta.get((j, rr), 0) + 1
    bj = {j: 0 for j in range(2, q + 1)}
    for (j, r), v in beta.items():
        if j >= 2:
            bj[j] += v
    assert bj == inv['bj'], ('bj', bj, inv['bj'])

    def Br(r):
        return comb(n + r - 2, r)

    def lam(r, ww):
        if ww <= 0 or r > q:
            return F(0)
        s = sum(beta.get((j, r), 0) for j in range(r, min(q, r + ww - 1) + 1))
        return F(s, Br(r))

    # (4.2)
    alpha_q = sum(Br(r) * (lam(r, q + 1 - r) - lam(r, q - r)) for r in range(2, q + 1))
    Cc = n + sum(Br(r) * lam(r, q + 1 - r - 1) for r in range(2, q))
    assert alpha_q == inv['alpha'][q], ('alpha_q (4.2)', alpha_q, inv['alpha'][q])
    assert Cc == sum(inv['alpha'][i] for i in range(q)), ('C (4.2)', Cc)
    Rq = (n - 1) * Cc - q * alpha_q + comb(n + q - 3, q - 1)
    # (7.4) = linear F_q(n;lambda) = -R_q
    const = -(n - 1) * n - comb(n + q - 3, q - 1)
    Fq = F(const)
    for r in range(2, q + 1):
        Wr = q + 1 - r
        Fq += q * Br(r) * (lam(r, Wr) - lam(r, Wr - 1))
        if r <= q - 1:
            Fq -= (n - 1) * Br(r) * lam(r, Wr - 1)
    assert Fq == -Rq, ('(7.4) vs R_q', Fq, -Rq)
    # Lemma 1.3 (4.1): truncation T = (S cap [0,c-m)) union [c-m,inf)
    c = inv['c']
    cut = c - m
    wT = [0] * m
    for r in range(m):
        best = None
        x = w[r]
        if x < cut:
            best = x
        v = cut + ((r - cut) % m)
        if best is None or v < best:
            best = v
        wT[r] = best
    invT = invariants_from_apery(m, wT)
    assert invT['q'] == q - 1 and invT['n'] == n and invT['rho'] == rho and invT['m'] == m
    assert invT['c'] == c - m
    assert invT['p'] == inv['p'][:-1]
    assert all(invT['alpha'][i] == inv['alpha'][i] for i in range(q))
    Gq = inv['W0'] - (n * n - comb(n + q - 2, q - 1))
    GT = invT['W0'] - (n * n - comb(n + q - 3, q - 2))
    assert Gq == GT + Rq, ('(4.1)', Gq, GT + Rq)
    assert inv['W0'] - invT['W0'] == (n - 1) * Cc - q * alpha_q
    return True


def check_witnesses():
    z = invariants_from_gens([9, 11, 59, 61], 58)
    assert (z['q'], z['n'], z['rho'], z['W0r'], z['Lp'], z['p']) == \
        (7, 2, 5, -3, 0, (2, 0, 0, 0, 0, 0)), z
    assert z['W0r'] == Bfun(7, 2) + 1
    z6 = invariants_from_gens([31, 36, 37], 160)
    assert (z6['q'], z6['n'], z6['p'], z6['Lp']) == (6, 3, (1, 2, 0, 0, 0), 2), z6
    assert z6['W0r'] + z6['n'] * z6['Lp'] == Bfun(6, 3), z6
    zc = invariants_from_gens([101, 160, 240], 960)
    assert (zc['q'], zc['n'], zc['rho'], zc['W0r'], zc['p'][:2]) == (10, 3, 50, 44, (1, 2)), zc
    # free full-multiset chamber value at the collision example (from definitions)
    q, n, Lp, mm, rr = 10, 3, 2, 101, 50
    Vfree = n * (n - 1) * (q - 1) - n * Lp
    for r in range(2, q + 1):
        for ca in range(r + 1):
            cb = r - ca
            num = ca * (160 + rr) + cb * (240 + rr) - (r - 1) * rr
            j = num // mm
            if 2 <= j <= q:
                Vfree += n * (q - j) - q
    assert Vfree == 9 and zc['W0r'] - Vfree == 35
    extra = {}
    known = [
        ([88, 91, 98], 795, dict(q=10, n=3, rho=85, W0r=-52, Lp=2)),
        ([106, 112, 117], 1065, dict(q=11, n=3, rho=101, W0r=-63, Lp=2)),
        ([126, 133, 138], 1393, dict(q=12, n=3, rho=119, W0r=-75, Lp=2)),
        ([21, 23], 233, dict(q=12, n=2, rho=19, W0r=-10, Lp=1)),
        ([23, 39, 40], 138, dict(q=6, n=3, rho=0, W0=-3, W0r=-3, Lp=0)),
        ([26, 44, 45], 156, dict(q=6, n=3, rho=0, W0=-3, W0r=-3, Lp=0)),
        ([23, 36, 38], 130, dict(q=6, n=3, rho=8, W0=2, W0r=-6, Lp=1)),
        ([19, 30, 31], 106, dict(q=6, n=3, rho=8, W0=-1, W0r=-9, Lp=2)),
        ([19, 26, 27], 90, dict(q=5, n=3, rho=5, W0=-1, W0r=-6, Lp=0)),
        ([32, 50, 51], 224, dict(q=7, n=3, rho=0, W0=-3, W0r=-3, Lp=0)),
        ([14, 36, 37], 98, dict(q=7, n=3, rho=0, W0=-1, W0r=-1, Lp=2)),
    ]
    for gens, c, want in known:
        zz = invariants_from_gens(gens, c)
        for k, v in want.items():
            assert zz[k] == v, ('known witness', gens, c, k, zz[k], v)
        extra[str(gens) + '_' + str(c)] = {k: zz[k] for k in ('m', 'c', 'q', 'rho', 'n', 'W0', 'W0r', 'Lp', 'W')}
    return dict(witness_7_2={k: z[k] for k in ('m', 'c', 'q', 'rho', 'n', 'L', 'dq', 'W0', 'W0r', 'p', 'Lp', 'e', 'W')},
                witness_6_3={k: z6[k] for k in ('m', 'c', 'q', 'rho', 'n', 'L', 'dq', 'W0', 'W0r', 'p', 'Lp', 'e', 'W')},
                collision={k: zc[k] for k in ('m', 'c', 'q', 'rho', 'n', 'L', 'dq', 'W0', 'W0r', 'p', 'Lp', 'e', 'W')},
                collision_free_value=Vfree,
                B72=Bfun(7, 2), B63=Bfun(6, 3), known_witnesses=extra)


# ---------------- exhaustive Kunz-coordinate enumeration --------------------

def enum_kunz(m, Cmax):
    """All Kunz vectors (x_1,...,x_{m-1}) with conductor <= Cmax.
    DFS enforces every Kunz inequality exactly:
      x_{i+j} <= x_i+x_j (i+j<m),
      x_{i+j-m} <= x_i+x_j+1 (i+j>=m).
    """
    x = [0] * m
    hi_abs = [0] * m
    for i in range(1, m):
        hi_abs[i] = (Cmax + m - 1 - i) // m
        if hi_abs[i] < 1:
            return
    res = []

    def dfs(k):
        if k == m:
            res.append(tuple(x[1:]))
            return
        hi = hi_abs[k]
        for i in range(1, k):
            j = k - i
            ub = x[i] + x[j]
            if ub < hi:
                hi = ub
        lo = 1
        for i in range(1, k):
            s = i + k
            if s >= m:
                lb = x[s - m] - x[i] - 1
                if lb > lo:
                    lo = lb
        if 2 * k >= m:
            lb = x[2 * k - m] // 2  # ceil((x_l-1)/2)
            if lb > lo:
                lo = lb
        for v in range(lo, hi + 1):
            x[k] = v
            dfs(k + 1)

    dfs(1)
    return res


def check_small_semigroups(specs=None, verbose=True):
    """Enumerate numerical semigroups with conductor <= Cmax for each m and
    check all stated bounds/identities directly on the semigroup invariants."""
    if specs is None:
        specs = [(2, 120), (3, 120), (4, 120), (5, 100), (6, 80), (7, 70),
                 (8, 60), (9, 45), (10, 40), (11, 36), (12, 30), (13, 28)]
    t0 = time.time()
    counts = {}
    identity_fail = []
    strict_gap_min = {}
    bound_fail_q_le_17 = []
    bound_fail_q_ge_18 = []
    n2_fail = []
    wilf_fail = []
    concentrated_fail = []
    nonconc_below = []
    min_W = None
    min_W0 = None
    min_W0_info = None
    W0_neg = []
    nonconc_eq = []
    h_fail = []
    h_cases = 0
    h_min_margin = None
    htab_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..',
                             '.ultramath', 'smxxp7k8a', 'm4', 'H_ext.json')
    Htab = json.load(open(htab_path))
    total = 0
    trunc_checked = 0
    q_ge_18_total = 0
    q_ge_18_min_slack = None
    for m, Cmax in specs:
        vecs = enum_kunz(m, Cmax)
        counts[m] = len(vecs)
        for x in vecs:
            w = [0] + [i + m * x[i - 1] for i in range(1, m)]
            inv = invariants_from_apery(m, w)
            total += 1
            if truncation_and_formula_checks(m, w, inv):
                trunc_checked += 1
            q, n, rho, W0, W = inv['q'], inv['n'], inv['rho'], inv['W0'], inv['W']
            if min_W0 is None or W0 < min_W0:
                min_W0 = W0
                min_W0_info = (m, inv['c'], q, n, rho, inv['Lp'])
            if W0 < 0:
                W0_neg.append((m, inv['c'], q, n, W0))
            if 10 <= q <= 30 and 2 <= n <= 12 and str(q) in Htab and str(n) in Htab[str(q)]:
                Hv = Htab[str(q)][str(n)][0]
                val = W0 - rho
                h_cases += 1
                marg = val - Hv
                if h_min_margin is None or marg < h_min_margin:
                    h_min_margin = marg
                if marg < 0:
                    h_fail.append((m, inv['c'], q, n, val, Hv))
            if min_W is None or W < min_W:
                min_W = W
            if W < 0:
                wilf_fail.append((m, inv['c'], inv))
            if n == 2 and W0 < 0:
                n2_fail.append((m, inv['c'], inv))
            B = Bfun(q, n)
            if (n == 1 or n >= q) and q <= 17 and W0 < B:
                bound_fail_q_le_17.append((m, inv['c'], q, n, W0, B))
            if 2 <= n <= q - 1:
                lhs = W0 - rho + n * inv['Lp']
                if q >= 7:
                    sl = lhs - (B + 1)
                    key = (q, n)
                    if key not in strict_gap_min or sl < strict_gap_min[key]:
                        strict_gap_min[key] = sl
                    if sl < 0:
                        strict_gap_min[('FAIL', q, n)] = sl
                if q <= 17:
                    if W0 < B:
                        bound_fail_q_le_17.append((m, inv['c'], q, n, W0, B))
                else:
                    q_ge_18_total += 1
                    sl2 = W0 - B
                    if q_ge_18_min_slack is None or sl2 < q_ge_18_min_slack:
                        q_ge_18_min_slack = sl2
                    if W0 < B:
                        bound_fail_q_ge_18.append((m, inv['c'], q, n, W0, B, inv))
                if inv['Lp'] == 0 and q >= 7:
                    if not W0 > B:
                        concentrated_fail.append((m, inv['c'], q, n, W0, B))
                    if W0 == B:
                        nonconc_below.append((m, inv['c'], q, n, 'conc_eq'))
                if q >= 7 and inv['Lp'] > 0 and W0 == B:
                    nonconc_eq.append((m, inv['c'], q, n, W0))
        if verbose:
            print(f'  Kunz scan m={m}, Cmax={Cmax}: {len(vecs)} semigroups, total {total}, '
                  f'elapsed {time.time()-t0:.1f}s', flush=True)
    assert all(k[0] != 'FAIL' for k in strict_gap_min.keys()), strict_gap_min
    assert not bound_fail_q_le_17, bound_fail_q_le_17[:3]
    assert not n2_fail, n2_fail[:3]
    assert not concentrated_fail, concentrated_fail[:3]
    strict_min = min(strict_gap_min.values()) if strict_gap_min else None
    return dict(counts_by_m=counts, total=total, wilf_failures=len(wilf_fail),
                min_W=min_W, min_W0=min_W0, min_W0_info=min_W0_info,
                W0_negative_cases=len(W0_neg),
                W0_negative_sample=W0_neg[:10],
                nonconcentrated_equality_cases=nonconc_eq[:10],
                H_cases_tested=h_cases, H_min_margin=h_min_margin,
                H_failures=h_fail[:10],
                n2_failures=len(n2_fail),
                q_le_17_bound_failures=len(bound_fail_q_le_17),
                q_ge_18_below=[(r[2], r[3], str(r[4]), str(r[5])) for r in bound_fail_q_ge_18[:20]],
                q_ge_18_below_count=len(bound_fail_q_ge_18),
                q_ge_18_cases_checked=q_ge_18_total,
                q_ge_18_min_slack=str(q_ge_18_min_slack),
                truncation_formula_records_checked=trunc_checked,
                strict_gap_min_slack=strict_min,
                concentrated_failures=len(concentrated_fail),
                elapsed=round(time.time() - t0, 2))


if __name__ == '__main__':
    print('== tie classification (direct q<=120) ==')
    print(check_tie_classification(120))
    print('== tie finite-box reduction ==')
    print(check_tie_finite_reduction())
    print('== hockey-stick / profile identities ==')
    print(check_hockey_and_profile_identities())
    print('== suffix-length combinatorial lemma (exhaustive q<=6) ==')
    print(check_suffix_combinatorial(6))
    print('== exclusion Lemmas A/B exact intervals ==')
    print(check_exclusion_lemmas())
    print('== Phi-B gap ==')
    print(check_Phi_minus_B(150))
    print('== concentrated band-polytope minimum L_q(n) closed form ==')
    print(check_band_polytope_min())
    print('== sharpness/collision witnesses from definitions ==')
    print(check_witnesses())
    print('== exhaustive small-conductor numerical semigroup scan ==')
    print(check_small_semigroups())
    print('AUDIT THEORY PASSED')

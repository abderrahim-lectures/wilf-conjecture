"""Exact integer utilities for numerical-semigroup invariants (D7 ledger)."""
from math import comb
import heapq


def apery_from_gens(gens):
    gens = sorted(set(int(g) for g in gens if g > 0))
    m = gens[0]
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
    assert all(v is not None for v in dist), gens
    return tuple(dist)


def apery_from_kunz(ks):
    m = len(ks) + 1
    w = [0] * m
    for r in range(1, m):
        w[r] = r + m * ks[r - 1]
    return tuple(w)


def apery_ok(w):
    m = len(w)
    if w[0] != 0:
        return False
    for r in range(1, m):
        if w[r] <= 0 or w[r] % m != r:
            return False
    for i in range(m):
        for j in range(i, m):
            s = (i + j) % m
            extra = 1 if i + j >= m else 0
            # w_i+w_j in S, so its residue's Apery element <= it
            if w[i] + w[j] < w[s] + extra * 0:
                # Actually w_s ≡ s mod m and w_i+w_j ≡ s mod m, no extra needed
                return False
    return True


def invariants_from_apery(w, want_C=False):
    m = len(w)
    if not apery_ok(w):
        raise ValueError("invalid Apery array")
    X = list(w)
    Xnz = X[1:]
    sums = set()
    for i in range(1, m):
        for j in range(i, m):
            s = w[i] + w[j]
            # only nonzero residue targets can be Apery; s % m !=0
            if s % m != 0:
                sums.add(s)
    prim = [x for x in Xnz if x not in sums]
    P = sorted([m] + prim)  # m always primitive (smallest positive)
    # Ensure m itself wasn't already in Xnz (it cannot be since residue 0)
    Pset = set(P)
    c = max(X) - m + 1
    # verify conductor
    assert max(X) == c + m - 1
    q = (c + m - 1) // m
    rho = q * m - c
    if q < 1:
        raise ValueError("bad q")
    alpha = [0] * (q + 1)
    plev = [0] * (q + 1)
    lev = [0] * m
    for r, x in enumerate(X):
        j = (x + rho) // m
        lev[r] = j
        assert 0 <= j <= q, (x, rho, m, q, j)
        if j <= q - 1:
            alpha[j] += 1
        else:
            if x not in Pset:
                alpha[q] += 1
    for x in P:
        j = (x + rho) // m
        if 0 <= j <= q:
            plev[j] += 1
    p_q = plev[q] if q < len(plev) else 0
    d_q = sum(alpha)
    if q >= 2:
        assert d_q == m - p_q, (d_q, m, p_q, alpha, q, rho, w)
    L = sum((q - i) * alpha[i] for i in range(q))
    n = sum(plev[1:q])
    e = len(P)
    W0 = n * L - q * d_q + rho
    W = e * L - c
    if q >= 2:
        assert W == W0 + p_q * (L - q), (W, W0, p_q, L, q)
    # top strip
    Ptop = sorted(x - q * m for x in P if (x + rho) // m == q)
    Cset = set()
    for r, x in enumerate(X):
        j = lev[r]
        if j <= q - 1:
            Cset.add(x - j * m)
        elif x not in Pset:
            Cset.add(x - q * m)
    W0box = set(range(-rho, m - rho))
    if q >= 2:
        assert W0box == Cset | set(Ptop) and not (Cset & set(Ptop))
    # maximal consecutive run of Ptop inside W0box
    ptop_sorted = sorted(set(Ptop))
    maxgap = 0
    if ptop_sorted:
        run = 1
        for a, b in zip(ptop_sorted, ptop_sorted[1:]):
            if b == a + 1:
                run += 1
            else:
                maxgap = max(maxgap, run)
                run = 1
        maxgap = max(maxgap, run)
    # R_q for p_{q-1}=0 (and q>=4)
    R = None
    if q >= 4 and plev[q - 1] == 0:
        H = d_q - alpha[q]
        B = comb(n + q - 3, q - 1)
        R = (n - 1) * H + B - q * alpha[q]
    return dict(
        m=m, c=c, q=q, rho=rho, e=e, n=n, L=L, d_q=d_q, p_q=p_q,
        alpha=tuple(alpha), plev=tuple(plev), P=tuple(P), W0=W0, W=W,
        J=maxgap, Ptop=tuple(Ptop), R_q=R, lev=tuple(lev),
        completion_rhs=(L - q) * (n * L - c), completion_lhs=L * W0,
        Cint=tuple(sorted(Cset)) if want_C else None,
    )


def invariants_from_gens(gens):
    return invariants_from_apery(apery_from_gens(gens))


def valid_kunz(ks, m):
    for i in range(1, m):
        ki = ks[i - 1]
        for j in range(i, m):
            kj = ks[j - 1]
            s = i + j
            if s < m:
                if ki + kj < ks[s - 1]:
                    return False
            elif s > m:
                if ki + kj + 1 < ks[s - m - 1]:
                    return False
            # s == m target residue 0, trivial since w_0=0 and nonneg
    return True


def enumerate_kunz(m, kmax):
    """All valid Kunz vectors with 1<=k_r<=kmax (incremental exact)."""
    ks = [0] * m  # index 1..m-1

    def rec(r):
        if r == m:
            yield tuple(ks[1:])
            return
        for v in range(1, kmax + 1):
            ks[r] = v
            ok = True
            # constraints whose target index is r
            # non-wrap: i+j=r, 1<=i<=j<r
            for i in range(1, r // 2 + 1):
                j = r - i
                if ks[i] + ks[j] < ks[r]:
                    ok = False
                    break
            if not ok:
                continue
            # wrap: i+j=r+m, 1<=i<=j<r
            for i in range(max(1, r + m - r), r):  # unreachable, kept clear below
                pass
            for i in range(1, r):
                j = r + m - i
                if i <= j < r:
                    if ks[i] + ks[j] + 1 < ks[r]:
                        ok = False
                        break
            if not ok:
                continue
            # constraints with one summand r and target s<=r (from wrap i+j=s+m)
            for j in range(1, r + 1):
                s = r + j - m
                if s >= 1 and s <= r:
                    if ks[r] + ks[j] + 1 < ks[s]:
                        ok = False
                        break
                elif s == 0:
                    pass
                # if s<0, non-wrap target r+j > r not assigned yet; handled later
                # if s>r, target not assigned yet
            if ok:
                yield from rec(r + 1)
        ks[r] = 0

    yield from rec(1)


def apery_generated(gens):
    """Apery wrt m=min(gens) of the semigroup generated by gens."""
    gens = sorted(set(int(g) for g in gens if g > 0))
    m = gens[0]
    INF = None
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
    if any(v is None for v in dist):
        raise ValueError("generators not cofinite")
    return tuple(dist)


def invariants_union(gens, conductor):
    """Invariants of <gens> union [conductor, infinity), exact integers.

    This is for S = <gens> cap N (with m=min(gens) in gens) union all integers >= conductor.
    It is a numerical semigroup for every conductor>=1; the actual conductor is recomputed.
    Complexity O(m |gens| + m^2) avoided: decomposability is tested through the
    input generating set and membership in S.
    """
    gens = sorted(set(int(g) for g in gens if g > 0))
    m = gens[0]
    w0 = apery_generated(gens)
    C = int(conductor)
    w = [0] * m
    for r in range(1, m):
        tail = C + ((r - C) % m)
        w[r] = min(w0[r], tail)
    w = tuple(w)
    maxw = max(w)
    c = maxw - m + 1
    q = (c + m - 1) // m
    rho = q * m - c
    if q < 2:
        raise ValueError("q<2 not supported by project identities")

    def in_S(x):
        return x >= 0 and w[x % m] <= x

    # decomposability of Apéry elements via the supplied generating set
    # (safe: a decomposition of an Apéry element x<c+m has both parts <c,
    # hence in <gens>, and one part contains an input generator)
    dec = [False] * m
    for r in range(1, m):
        x = w[r]
        for g in gens:
            if g < x and in_S(x - g):
                dec[r] = True
                break
    prim_flag = [False] * m
    for r in range(1, m):
        prim_flag[r] = not dec[r]
    alpha = [0] * (q + 1)
    plev = [0] * (q + 1)
    alpha[0] = 1
    plev[1] += 1  # m itself
    for r in range(1, m):
        lev = (w[r] + rho) // m
        if lev <= q - 1:
            alpha[lev] += 1
        elif lev == q:
            if dec[r]:
                alpha[q] += 1
        else:
            raise AssertionError(("bad level", w[r], lev, q, rho, m))
        if prim_flag[r]:
            plev[lev] += 1
    d_q = sum(alpha)
    p_q = plev[q]
    assert d_q == m - p_q, (d_q, m, p_q, alpha, plev)
    L = sum((q - i) * alpha[i] for i in range(q))
    n = sum(plev[1:q])
    e = len(gens)  # not minimal if gens redundant; compute from prim flags instead
    e = 1 + sum(1 for r in range(1, m) if prim_flag[r])
    W0 = n * L - q * d_q + rho
    W = e * L - c
    assert W == W0 + p_q * (L - q), (W, W0, p_q, L, q)
    # Ptop shifts and longest run J
    Ptop = []
    pt = [False] * m
    for r in range(1, m):
        lev = (w[r] + rho) // m
        if lev == q and prim_flag[r]:
            off = w[r] - q * m
            Ptop.append(off)
            pt[off + rho] = True
    J = 0
    cur = 0
    for flag in pt:
        if flag:
            cur += 1
            J = max(J, cur)
        else:
            cur = 0
    R = None
    if q >= 4 and plev[q - 1] == 0:
        H = d_q - alpha[q]
        B = comb(n + q - 3, q - 1)
        R = (n - 1) * H + B - q * alpha[q]
    return dict(
        m=m, c=c, q=q, rho=rho, e=e, n=n, L=L, d_q=d_q, p_q=p_q,
        alpha=tuple(alpha), plev=tuple(plev), P=tuple([m] + [w[r] for r in range(1, m) if prim_flag[r]]),
        W0=W0, W=W, J=J, Ptop=tuple(sorted(Ptop)), R_q=R,
        completion_rhs=(L - q) * (n * L - c), completion_lhs=L * W0,
    )

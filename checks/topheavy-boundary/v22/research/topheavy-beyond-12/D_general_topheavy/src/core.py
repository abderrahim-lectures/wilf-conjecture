#!/usr/bin/env python3
"""Exact core for top-heavy numerical-semigroup obstructions.

All arithmetic uses Python int / fractions.Fraction only.  Conventions follow
results/topheavy-beyond-11.md section 1 (and results/topheavy-beyond-9.md).
"""
from fractions import Fraction
from math import comb, ceil, floor, gcd
import heapq

# ---------------------------------------------------------------------------
# Kunz enumeration (all semigroups of multiplicity m with max k_i <= qmax)
# ---------------------------------------------------------------------------

def kunz_ok(m, k):
    """Exact Kunz inequalities for k=[0,k1,...,k_{m-1}], k_i>=1."""
    if len(k) != m or k[0] != 0:
        return False
    for i in range(1, m):
        if k[i] < 1:
            return False
    for i in range(1, m):
        for j in range(i, m):
            s = i + j
            if s < m:
                if k[i] + k[j] < k[s]:
                    return False
            elif s > m:
                if k[i] + k[j] + 1 < k[s - m]:
                    return False
            else:
                # i+j=m: w_i+w_j = m(k_i+k_j)+m is in S; Apéry residue 0 is 0
                if k[i] + k[j] < 1:
                    return False
    return True


def gen_kunz(m, qmax):
    """Yield all valid Kunz vectors with 1 <= k_i <= qmax (hence depth <= qmax)."""
    if m == 2:
        for v in range(1, qmax + 1):
            yield (0, v)
        return
    k = [0] * m

    def rec(i):
        if i == m:
            yield tuple(k)
            return
        for v in range(1, qmax + 1):
            k[i] = v
            ok = True
            # i = a + (i-a), both < i already fixed (a>=1)
            for a in range(1, i // 2 + 1):
                if k[a] + k[i - a] < v:
                    ok = False
                    break
            if ok:
                for a in range(1, i + 1):
                    s = a + i
                    if s > m and k[a] + v + 1 < k[s - m]:
                        ok = False
                        break
            if ok:
                yield from rec(i + 1)
        k[i] = 0

    yield from rec(1)


def kunz_to_apery(m, k):
    return [i + m * k[i] for i in range(m)]


# ---------------------------------------------------------------------------
# Apéry / semigroup invariants
# ---------------------------------------------------------------------------

def apery_from_gens(m, gens):
    """Dijkstra Apéry set of <gens> modulo m; None if gcd != 1."""
    gs = sorted(set([m] + list(gens)))
    if gcd(*gs) != 1:
        return None
    INF = 10**30
    dist = [INF] * m
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d != dist[r]:
            continue
        for g in gs:
            nr = (r + g) % m
            nd = d + g
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    if any(x >= INF for x in dist):
        return None
    return dist


def in_S(x, X, m):
    """Membership in the semigroup whose Apéry set mod m is X (X[0]=0)."""
    if x < 0:
        return False
    return x >= X[x % m]


def compute_primitives(m, X):
    """Minimal generators of S from its Apéry set X (exact)."""
    # Every nonzero primitive is in {m} u (X\{0}).
    # For x in X\{0}: x is decomposable iff x = y + z with y,z in S\{0}.
    # Since X is the Apéry set, replacing a summand by its Apéry minimum keeps
    # the difference in S; hence it suffices to test y = X[r], 1<=r<m.
    P = [m]
    for rx in range(1, m):
        x = X[rx]
        dec = False
        for r in range(1, m):
            y = X[r]
            if y >= x:
                continue
            z = x - y
            if z >= m and in_S(z, X, m):
                dec = True
                break
        if not dec:
            P.append(x)
    P.sort()
    return P


def invariants_from_apery(m, X):
    """Compute all exact invariants from an Apéry set X (X[0]=0)."""
    if X[0] != 0:
        raise ValueError("X[0] must be 0")
    for r in range(m):
        if (X[r] - r) % m != 0:
            raise ValueError("Apéry residue mismatch")
    # closure check X[r]+X[s] >= X[(r+s)%m]
    for r in range(m):
        for s in range(m):
            if X[r] + X[s] < X[(r + s) % m]:
                raise ValueError("Apéry closure failure")
    c = max(X) - m + 1
    F = c - 1
    q = (c + m - 1) // m
    rho = q * m - c
    if q < 2:
        raise ValueError("q<2 (boundary case not supported by level identities)")
    P = compute_primitives(m, X)
    e = len(P)
    Lset = [x for x in range(0, c) if in_S(x, X, m)]
    ell = len(Lset)
    n = sum(1 for p in P if p < c)

    def lev(x):
        return (x + rho) // m

    alpha = [0] * (q + 1)
    p = [0] * (q + 1)
    # alpha_0 = 1 always (0 in X_0)
    alpha[0] = 1
    # m is primitive; place it
    lm = lev(m)
    if lm <= q - 1:
        p[lm] += 1
    elif lm == q:
        p[q] += 1
    else:
        raise ValueError("m level out of range")
    Pset = set(P)
    for r in range(1, m):
        x = X[r]
        l = lev(x)
        if l <= q - 1:
            alpha[l] += 1
            if x in Pset:
                p[l] += 1
        elif l == q:
            if x in Pset:
                p[q] += 1
            else:
                alpha[q] += 1
        else:
            raise ValueError("Apéry level out of range")
    # profile p_j for 1..q-1: for q>=2 note m in P_1 but not X_1; p[1]=1+alpha[1]
    if q >= 2:
        assert p[1] == alpha[1] + 1
    assert sum(p[1:q]) == n if q >= 2 else n == 0
    H = sum(alpha[:q])
    dq = H + alpha[q]
    assert H + alpha[q] + p[q] == m
    assert dq == m - p[q]
    # |L| from alpha and directly
    ell_alpha = sum((q - i) * alpha[i] for i in range(q))
    assert ell_alpha == ell
    W0 = n * ell - q * dq + rho
    W = e * ell - c
    assert W == W0 + p[q] * (ell - q)
    delta = sum((q - 1 - j) * alpha[j] for j in range(1, q - 1))
    D0 = H - n
    A0 = (q - n) * D0 + q * alpha[q] - n * (n - 1 + delta)
    B0 = (q - 1) * D0 - (n + alpha[q]) * delta

    def cdiv(a, b):
        # ceil(a/b) for b>0
        return -((-a) // b)

    pmin = max(0, cdiv(B0 - H - alpha[q] + 1, delta + 1))
    pmax_terms = []
    d1 = H + delta - 1
    if d1 > 0:
        pmax_terms.append((A0 - 1) // d1)
    else:
        if A0 - 1 < 0:
            pmax_terms.append(-1)
    d2 = H - 1
    if d2 > 0:
        pmax_terms.append((A0 - B0 - 1) // d2)
    else:
        if A0 - B0 - 1 < 0:
            pmax_terms.append(-1)
    pmax = min(pmax_terms) if pmax_terms else 10**18
    if (d1 > 0) and (A0 - 1) < 0:
        pmax = min(pmax, (A0 - 1) // d1)
    if (d2 > 0) and (A0 - B0 - 1) < 0:
        pmax = min(pmax, (A0 - B0 - 1) // d2)
    # truncation T invariants (valid q>=3)
    # T = (S cap [0,c-m)) u [c-m,inf); same m,rho, depth q-1.
    # its Apéry set: for r with X[r] < c-m keep X[r], else? Use formula:
    # X_j(T)=X_j(S) for j<=q-2; p_{q-1}(T)=p_{q-1}+p_q+alpha_q;
    # alpha_{q-1}(T)=alpha_{q-1}-p_{q-1}; |L(T)|=ell-H.
    ellT = ell - H
    nT = n - p[q - 1]
    WT = None
    if q >= 3:
        # Compute T directly from its Apéry set to avoid formula slips:
        # T = (S cap [0,c-m)) u [c-m, inf). Construct by membership.
        def in_T(x):
            if x >= c - m:
                return True
            return in_S(x, X, m)
        # Apéry of T wrt m: minimal x>=0 in T with x%m=r and x-m not in T
        XT = [0] * m
        for r in range(m):
            x = r
            # find minimal in T
            # bound: c+m
            while not in_T(x):
                x += m
            XT[r] = x
        invT = invariants_from_apery_raw(m, XT, compute_criterion=False) if False else None
        # recompute depth and |L(T)| / W0(T) using level formulas from alphaT
        cT = max(XT) - m + 1
        qT = (cT + m - 1) // m
        rhoT = qT * m - cT
        assert qT == q - 1 and rhoT == rho
        # alpha(T), p(T) from XT of depth q-1 (avoid recursion)
        alphaT = [0] * (q)
        pT = [0] * (q)
        alphaT[0] = 1
        PT = compute_primitives(m, XT)
        PTset = set(PT)
        lmT = (m + rho) // m
        if lmT <= qT - 1:
            pT[lmT] += 1
        elif lmT == qT:
            pT[qT] += 1
        for r in range(1, m):
            x = XT[r]
            l = (x + rho) // m
            if l <= qT - 1:
                alphaT[l] += 1
                if x in PTset:
                    pT[l] += 1
            elif l == qT:
                if x in PTset:
                    pT[qT] += 1
                else:
                    alphaT[qT] += 1
        ellT_direct = sum((qT - i) * alphaT[i] for i in range(qT))
        assert ellT_direct == len([x for x in range(0, cT) if in_T(x)])
        dqT = m - pT[qT]
        W0T = nT * ellT_direct - qT * dqT + rhoT
        WT = len(PT) * ellT_direct - cT
        assert W0T == WT - pT[qT] * (ellT_direct - qT)
        # cross-check with truncation formulas
        assert ellT_direct == ellT
        assert nT == sum(pT[1:qT])
        assert pT[qT] == p[q - 1] + p[q] + alpha[q]
        assert alphaT[qT] == alpha[q - 1] - p[q - 1]
        assert len(PT) == e + alpha[q]
    return dict(
        m=m, X=X, c=c, F=F, q=q, rho=rho, P=P, e=e, Lset=Lset, ell=ell,
        n=n, alpha=alpha, p=p, H=H, dq=dq, W0=W0, W=W,
        delta=delta, D0=D0, A0=A0, B0=B0, pmin=pmin, pmax=pmax,
        criterion=pmin <= pmax, ellT=ellT, nT=nT, WT=WT,
    )


def invariants_from_kunz(m, k):
    return invariants_from_apery(m, kunz_to_apery(m, k))


def invariants_from_gens(m, gens):
    X = apery_from_gens(m, gens)
    if X is None:
        return None
    return invariants_from_apery(m, X)


# ---------------------------------------------------------------------------
# Criterion checks / brute-force validation on formal data (q,n,alpha,p,alpha_q)
# ---------------------------------------------------------------------------

def formal_data(q, n, alpha, p, alpha_q, p_q, rho):
    """Exact top-heavy formal-signature arithmetic.

    alpha: list length q, alpha[0..q-1] with alpha[0]=1.
    p: list length q (p[0..q-1], p[0]=0, p[1..q-1] are the lower profile;
       if a length q+1 list is given it is sliced to p[:q]).
    alpha_q, p_q: top-level counts; rho: 0<=rho."""
    alpha = list(alpha[:q])
    p = list(p[:q])
    assert len(alpha) == q and alpha[0] == 1
    assert len(p) == q and p[0] == 0
    assert sum(p[1:q]) == n
    assert p[1] == alpha[1] + 1
    H = sum(alpha)
    L = q + sum((q - i) * alpha[i] for i in range(1, q))
    m = H + alpha_q + p_q
    c = q * m - rho
    e = n + p_q
    dq = H + alpha_q
    W0 = n * L - q * dq + rho
    W = e * L - c
    assert W == W0 + p_q * (L - q)
    delta = sum((q - 1 - i) * alpha[i] for i in range(1, q - 1))
    D0 = H - n
    A0 = (q - n) * D0 + q * alpha_q - n * (n - 1 + delta)
    B0 = (q - 1) * D0 - (n + alpha_q) * delta
    # truncation T: depth qT=q-1, same m,rho
    qT = q - 1
    alphaT = alpha[:q - 1] + [alpha[q - 1] - p[q - 1]]
    pT = p[:q - 1] + [p[q - 1] + p_q + alpha_q]
    nT = sum(pT[1:qT]) if qT >= 2 else 0
    assert nT == n - p[q - 1]
    eT = n + p_q + alpha_q
    assert eT == nT + pT[qT] if qT >= 2 else eT == pT[1]
    dqT = m - pT[qT]
    L_T = qT + sum((qT - i) * alphaT[i] for i in range(1, qT))
    assert L_T == L - H
    cT = qT * m - rho
    W0T = nT * L_T - qT * dqT + rho
    WT = eT * L_T - cT
    assert WT == W0T + pT[qT] * (L_T - qT)
    return dict(H=H, L=L, m=m, c=c, e=e, dq=dq, W0=W0, W=W, delta=delta,
                D0=D0, A0=A0, B0=B0, ellT=L_T, nT=nT,
                alphaT=alphaT, pT=pT, W0T=W0T, WT=WT)


def ceil_div(a, b):
    assert b > 0
    return -((-a) // b)


def criterion_interval(q, n, alpha, p, alpha_q):
    alpha = list(alpha[:q])
    H = sum(alpha)
    delta = sum((q - 1 - i) * alpha[i] for i in range(1, q - 1))
    D0 = H - n
    A0 = (q - n) * D0 + q * alpha_q - n * (n - 1 + delta)
    B0 = (q - 1) * D0 - (n + alpha_q) * delta
    pmin = max(0, ceil_div(B0 - H - alpha_q + 1, delta + 1))
    pmax_terms = []
    d1 = H + delta - 1
    if d1 > 0:
        pmax_terms.append((A0 - 1) // d1)
    elif A0 - 1 < 0:
        pmax_terms.append(-1)
    d2 = H - 1
    if d2 > 0:
        pmax_terms.append((A0 - B0 - 1) // d2)
    elif A0 - B0 - 1 < 0:
        pmax_terms.append(-1)
    pmax = min(pmax_terms) if pmax_terms else 10**18
    return pmin, pmax, A0, B0, delta, D0, H


def brute_criterion(q, n, alpha, p, alpha_q, p_q_max=200, rho_max=200):
    """Brute check whether there exist integers 0<=p_q<=p_q_max, 0<=rho<=rho_max
    with W(S)<0<=W(T) for this formal signature.  Returns list of (p_q,rho)
    witnesses (or first)."""
    alpha = list(alpha[:q])
    H = sum(alpha)
    L = q + sum((q - i) * alpha[i] for i in range(1, q))
    found = []
    for p_q in range(0, p_q_max + 1):
        m = H + alpha_q + p_q
        if m <= 0:
            continue
        # rho is constrained 0<=rho<=m-1; also c=qm-rho, W0=nL-q(m-pq)+rho? use formulas
        c = q * m  # rho=0 baseline
        e = n + p_q
        for rho in range(0, min(m - 1, rho_max) + 1):
            W0 = n * L - q * (H + alpha_q) + rho
            W = e * L - (q * m - rho)
            # T invariants
            ellT = L - H
            qT = q - 1
            nT = n - p[q - 1]
            alphaT = alpha[:q - 1] + [alpha[q - 1] - p[q - 1]]
            pTq = p[q - 1] + p_q + alpha_q
            dqT = m - pTq
            W0T = nT * ellT - qT * dqT + rho
            WT = (e + alpha_q) * ellT - (qT * m - rho)
            if W < 0 and WT >= 0:
                found.append((p_q, rho))
                return found
    return found

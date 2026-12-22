#!/usr/bin/env python3
"""Independent reference implementation of numerical-semigroup invariants.

Everything is computed from the definitions in exact Python integer arithmetic.
No code is imported from other members' scripts.
"""
from math import comb
from itertools import combinations_with_replacement


def Phi(q, n):
    """Phi_q(n) = -C(n,3) - sum_{r=4}^{q-1} C(n+r-2,r)."""
    return -comb(n, 3) - sum(comb(n + r - 2, r) for r in range(4, q))


def Kfun(q, n):
    """K_q(n) = n(n-1)(q-1) + C(n+q-2,q-1) - n^2."""
    return n * (n - 1) * (q - 1) + comb(n + q - 2, q - 1) - n * n


def closure_below(gens, bound):
    """Boolean bytearray r with r[x]=1 iff x<bound is a nonneg combination of gens."""
    r = bytearray(bound)
    r[0] = 1
    gens = sorted(gens)
    for x in range(bound):
        if r[x]:
            for g in gens:
                y = x + g
                if y < bound:
                    r[y] = 1
    return r


def semigroup_from_gens_plus_tail(gens, c, bound=None):
    """S = <gens> union [c,infty), returned as membership bytearray on [0,bound)."""
    if bound is None:
        bound = c + max(gens) + 1
    r = bytearray(bound)
    # additive closure of gens below bound
    reach = closure_below(gens, bound)
    for x in range(bound):
        r[x] = 1 if (x >= c or reach[x]) else 0
    return r


def compute_invariants(inS, m, c=None, exact_beta=True):
    """Compute all invariants from a membership oracle inS (list/bytearray).

    inS must be correct on [0, c+m); we take c as given or find it.
    """
    if c is None:
        # assume membership array correct up to its length; find conductor
        c = 0
        for x in range(len(inS) - 1, -1, -1):
            if not inS[x]:
                c = x + 1
                break
    q = (c + m - 1) // m
    rho = q * m - c
    lim = c + m
    assert len(inS) >= lim
    assert not inS[c - 1], "c-1 must be a gap"
    assert all(inS[x] for x in range(c, lim)), "tail must be filled"

    # Apéry set w.r.t. m: least S-element in each residue class
    apery = [None] * m
    for x in range(lim):
        if inS[x]:
            r = x % m
            if apery[r] is None:
                apery[r] = x
    assert all(w is not None for w in apery)
    assert len(set(apery)) == m

    def level(x):
        return (x + rho) // m

    # primitives: positive S-elements not a sum of two positive S-elements.
    def is_primitive(p):
        if p <= 0 or not inS[p]:
            return False
        for a in range(1, p // 2 + 1):
            if inS[a] and inS[p - a]:
                return False
        return True

    P = [p for p in range(1, lim) if is_primitive(p)]
    Pset = set(P)
    assert min(P) == m
    # primitives in [c, c+m) (top primitives)
    Pq = [p for p in P if p >= c]
    assert all(c <= p < c + m for p in Pq)
    assert set(Pq) <= set(apery)

    # L = S cap [0,c)
    L = [x for x in range(c) if inS[x]]
    Lcnt = len(L)

    # profile below c
    pj = [0] * (q + 1)
    for p in P:
        if p < c:
            j = level(p)
            assert 1 <= j <= q - 1
            pj[j] += 1
    n = sum(pj[1:q])
    Pleft = [p for p in P if p < c]

    # alpha: X_j counts, with alpha_q = |X_q \ P|
    alpha = [0] * (q + 1)
    for x in apery:
        j = level(x)
        assert 0 <= j <= q
        alpha[j] += 1
    assert alpha[0] == 1 and apery.count(0) == 1
    Xq = [x for x in apery if level(x) == q]
    alpha[q] = sum(1 for x in Xq if x not in Pset)
    assert len(Xq) == alpha[q] + len(Pq)

    # d_q computed directly from D = (S^+ + S^+) cap I_q
    dq_direct = 0
    for x in range(q * m - rho, q * m - rho + m):
        if x < 0 or x >= c:
            pass
        # x in D iff x = a+b with a,b in S, a,b>=1
        dec = False
        for a in range(1, x // 2 + 1):
            if inS[a] and inS[x - a]:
                dec = True
                break
        if dec:
            dq_direct += 1
    assert dq_direct == sum(alpha), (dq_direct, sum(alpha), alpha)

    W0 = n * Lcnt - q * dq_direct + rho
    F = W0 - rho
    phi = Phi(q, n)
    G = W0 - phi
    strong_gap = F - phi

    # exact-length beta_{j,r} with respect to B = Pleft \ {m}
    B = [p for p in Pleft if p != m]
    beta = {}
    b = [0] * (q + 1)
    if exact_beta:
        # sumsets of exactly r B-elements; track minimal length per value.
        # We only care about values < c+m (Apéry elements live there).
        maxr = q
        # cur = set of sums of exactly r elements (with repetition)
        cur = {0}
        seen_short = {0}
        for r in range(1, maxr + 1):
            nxt = set()
            for s in cur:
                for a in B:
                    v = s + a
                    if v < lim:
                        nxt.add(v)
            cur = nxt
            new = cur - seen_short
            for x in new:
                if x in Pset:
                    continue
                if x not in apery:
                    # only Apéry elements are counted (X_j etc.)
                    continue
                j = level(x)
                if 0 <= j <= q:
                    beta[(j, r)] = beta.get((j, r), 0) + 1
            seen_short |= cur
            if not cur:
                break
        for (j, r), v in beta.items():
            if r >= 2:
                b[j] += v

    D = sum(b[2:q + 1])
    J = sum(j * b[j] for j in range(2, q + 1))
    Lp = sum((j - 1) * pj[j] for j in range(1, q))

    # identity checks
    assert sum((q - i) * alpha[i] for i in range(q)) == Lcnt, "Eliahou |L| identity"
    assert m == 1 + sum(alpha[1:q]) + alpha[q] + len(Pq), "m = C + alpha_q + p_q"
    if exact_beta:
        rhs_F = n * (n - 1) * (q - 1) - n * Lp + (n - 1) * q * D - n * J
        assert F == rhs_F, ("F identity", F, rhs_F)
        rhs_F2 = n * (n - 1) * (q - 1) - n * Lp + sum((n * (q - j) - q) * b[j] for j in range(2, q + 1))
        assert F == rhs_F2, ("F b_j identity", F, rhs_F2)
        if q >= 4:
            assert G == Kfun(q, n) + rho - n * Lp + sum((n * (q - j) - q) * b[j] for j in range(2, q + 1)), "G identity"
            assert strong_gap == Kfun(q, n) - n * Lp + sum((n * (q - j) - q) * b[j] for j in range(2, q + 1)), "strong identity"
    if q >= 4:
        assert Phi(q, n) == n * n - comb(n + q - 2, q - 1), "Phi closed form"

    return dict(m=m, c=c, q=q, rho=rho, n=n, L=Lcnt, dq=dq_direct, P=P, Pleft=Pleft,
                Pq=Pq, pj=pj, alpha=alpha, beta=beta, b=b, D=D, J=J, Lp=Lp,
                apery=apery, W0=W0, F=F, Phi=phi, G=G, strong_gap=strong_gap,
                inS=inS)


def gen_kunz(m, qmax):
    """All Kunz coordinate vectors x[1..m-1] in [1,qmax] satisfying Kunz inequalities."""
    x = [0] * m
    out = []

    def rec(i):
        if i == m:
            out.append(tuple(x))
            return
        for v in range(1, qmax + 1):
            x[i] = v
            ok = True
            # subadditivity: x[a] + x[b] >= x[a+b] (a+b < m)
            for a in range(1, i // 2 + 1):
                if x[a] + x[i - a] < v:
                    ok = False
                    break
            if ok:
                # x[a] + x[i] + 1 >= x[a+i-m] if a+i >= m
                for a in range(1, i + 1):
                    if a + i >= m and x[a] + x[i] + 1 < x[a + i - m]:
                        ok = False
                        break
            if ok:
                rec(i + 1)
        x[i] = 0

    rec(1)
    return out


def semigroup_from_kunz(x, m):
    """Membership bytearray up to bound from Kunz coords x[1..m-1] (w_i = i + m x_i)."""
    w = [0] + [i + m * x[i] for i in range(1, m)]
    c = max(w) - m + 1
    lim = c + m
    inS = bytearray(lim)
    for s in range(lim):
        inS[s] = 1 if s >= w[s % m] else 0
    return inS, c

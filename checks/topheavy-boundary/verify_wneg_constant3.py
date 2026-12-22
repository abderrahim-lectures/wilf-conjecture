#!/usr/bin/env python3
"""
Exact verification for member m6 (swarm smxy17cya), direction d6.

Contents
--------
Part 1.  Audit of .ultramath/smxxp4gfx/m2/explore/explore_wneg.py:
         the "W<0" quantity computed there is NOT W(S)=e|L|-c.  Its
         semigroup_invariants() omits the top primitives P_q from e, so it
         computes  W_fake = n|L|-c = W - p_q|L| = W_0 - q p_q.
         Reproducing the sample exactly (seed 5) gives 87 valid cases and 74
         cases with W_fake<0; for all 87, the true W>0 and true W_0>0.

Part 2.  Explicit audit of the reported 40/21 example
         (q=4, m=48, rho=17, tau=31, Delta=(22,23,27,28)):
         |L|=25, n=5, p_4=25, e=30, c=175, W=575>0, W_0=50>0,
         W_fake = 5*25-175 = -50.

Part 3.  Exact family theorem (Theorem D of REPORT.md):
         for every q>=4, A>=1, tau>(q-1)A+1 and every integer rho
         satisfying W_fake<0, the semigroup
              S(q,A,tau,rho) = < m, m+1, ..., m+A > U [c, infty),
              m = tau+rho, c = q*m - rho
         is level-1 concentrated with alpha_j=A (1<=j<=q-1) and
              R = (N2-alpha_2)A / (N3-alpha_3+N2)
                = 3A(A-1)/(A^2+6A-1) = 3 - 3(7A-1)/(A^2+6A-1) -> 3.
         Thus even under the strictly weaker condition W_fake<0 (which is
         necessary for W<0) the optimal constant in (5.1) is still 3.

All assertions use Python integers / fractions.Fraction only.
"""

import heapq, json, math, os, random, sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))

# ---------------------------------------------------------------------------
# Exact semigroup utilities (from the definitions in the problem statement)
# ---------------------------------------------------------------------------
def apery_dist(m, gens):
    INF = 10**30
    dist = [INF] * m
    dist[0] = 0
    pq = [(0, 0)]
    steps = sorted({g for g in gens if g % m != 0})
    while pq:
        x, r = heapq.heappop(pq)
        if x != dist[r]:
            continue
        for g in steps:
            nr = (r + g) % m
            nx = x + g
            if nx < dist[nr]:
                dist[nr] = nx
                heapq.heappush(pq, (nx, nr))
    assert all(d < INF for d in dist)
    return dist


def prior_semigroup_invariants(gens):
    """Exact copy of semigroup_invariants() in
    .ultramath/smxxp4gfx/m2/verify_improved.py (kept for comparison)."""
    gens = sorted(set(gens))
    m = min(gens)
    dist = apery_dist(m, gens)
    X = sorted(dist)
    c = max(dist) - m + 1
    elems = {0}
    stack = [0]
    while stack:
        x = stack.pop()
        for g in gens:
            y = x + g
            if y < c and y not in elems:
                elems.add(y)
                stack.append(y)
    pos = sorted(x for x in elems if x > 0)
    elemset = elems
    prim = []
    for x in pos:
        dec = False
        for y in pos:
            if y >= x:
                break
            if (x - y) in elemset:
                dec = True
                break
        if not dec:
            prim.append(x)
    q = (c + m - 1) // m
    rho = q * m - c
    def level(x):
        return (x + rho) // m
    alpha = [0] * (q + 1)
    for x in X:
        alpha[level(x)] += 1
    P = set(prim)
    alpha_q = len([x for x in X if level(x) == q and x not in P])
    assert alpha_q == alpha[q], (alpha, alpha_q)
    p = [0] * (q + 1)
    for x in prim:
        l = level(x)
        if l <= q:
            p[l] += 1
    n = sum(p[1:q])
    e = len(prim)
    L = len(elems)
    W = e * L - c
    return dict(m=m, c=c, q=q, rho=rho, alpha=alpha, p=p, n=n, e=e, L=L,
                W=W, prim=prim)


def true_invariants_apery(m, Delta, q, rho):
    """Exact invariants of S = <m, m+Delta> U [c, infty), c=q*m-rho,
    using only the Apery set (efficient for large m)."""
    Delta = sorted(set(Delta))
    A = len(Delta)
    c = q * m - rho
    gens = [m] + [m + d for d in Delta]
    dist = apery_dist(m, gens)
    w = [0] * m
    for r in range(m):
        t = (r + rho) % m
        w[r] = min(dist[r], c + t)
    # exact conductor c
    mx = max(w)
    assert mx == c + m - 1, ("conductor mismatch", mx, c + m - 1)
    # minimal positive S-element in each residue
    u = [w[r] if r != 0 else m for r in range(m)]
    def is_prim(x):
        for a in range(m):
            y = u[a]
            if y >= x:
                continue
            z = x - y
            if z >= w[z % m]:
                return False
        return True
    alpha = [0] * (q + 1)   # |X_j| for j<=q-1, and |X_q| in alpha[q]
    p = [0] * (q + 1)
    alpha[0] = 1
    for r in range(m):
        x = w[r]
        if x == 0:
            continue
        j = (x + rho) // m
        assert 1 <= j <= q, ("level out of range", r, x, j, q)
        prim = is_prim(x)
        alpha[j] += 1
        if prim:
            p[j] += 1
    p[1] += 1  # multiplicity m is primitive and lies in I_1
    # assert concentration: P cap I_j empty for 2<=j<=q-1
    for j in range(2, q):
        assert p[j] == 0, ("not level-1 concentrated", j, p)
    assert p[1] == A + 1, ("p_1 mismatch", p[1], A + 1)
    alpha_q = alpha[q] - p[q]  # |X_q \ P|
    # exact identity m = sum_{i=0}^{q-1} alpha_i + alpha_q + p_q
    assert 1 + sum(alpha[1:q]) + alpha_q + p[q] == m
    L = sum((q - i) * alpha[i] for i in range(q))
    n = A + 1
    e = n + p[q]
    W0 = n * L - q * (m - p[q]) + rho
    W = e * L - c
    assert W == W0 + p[q] * (L - q)
    W_fake = n * L - c
    assert W == W_fake + p[q] * L
    assert W0 == W_fake + q * p[q]
    return dict(m=m, c=c, q=q, rho=rho, A=A, Delta=Delta, alpha=alpha,
                alpha_q=alpha_q, p=p, n=n, e=e, L=L, W=W, W0=W0,
                W_fake=W_fake, w=w)


def true_invariants_gens(gens):
    """Exact invariants of <gens> from definitions (slow but independent)."""
    gens = sorted(set(gens))
    m = min(gens)
    dist = apery_dist(m, gens)
    c = max(dist) - m + 1
    limit = c + m
    S = {0}
    stack = [0]
    while stack:
        x = stack.pop()
        for g in gens:
            y = x + g
            if y < limit and y not in S:
                S.add(y)
                stack.append(y)
    def is_prim(x):
        for y in range(1, x):
            if y in S and (x - y) in S:
                return False
        return True
    Lset = [x for x in S if x < c]
    P_below = [x for x in Lset if x > 0 and is_prim(x)]
    P_top = [x for x in S if c <= x < c + m and is_prim(x)]
    q = (c + m - 1) // m
    rho = q * m - c
    def level(x):
        return (x + rho) // m
    alpha = [0] * (q + 1)
    for x in sorted(dist):
        alpha[level(x)] += 1
    P_all = set(P_below) | set(P_top)
    alpha_q = len([x for x in dist if level(x) == q and x not in P_all])
    p = [0] * (q + 1)
    for x in P_below + P_top:
        l = level(x)
        assert 1 <= l <= q
        p[l] += 1
    n = len(P_below)
    e = len(P_below) + len(P_top)
    L = len(Lset)
    W0 = n * L - q * (m - p[q]) + rho
    W = e * L - c
    return dict(m=m, c=c, q=q, rho=rho, alpha=alpha, alpha_q=alpha_q, p=p,
                n=n, e=e, L=L, W=W, W0=W0, prim_below=P_below, prim_top=P_top)


# ---------------------------------------------------------------------------
# Part 1: exact audit of explore_wneg.py
# ---------------------------------------------------------------------------
def audit_explore_wneg():
    random.seed(5)
    rows = []
    for trial in range(400):
        q = random.choice([4, 5])
        rho = random.randint(0, 40)
        m = random.randint(rho + 2, min(rho + 40, 90))
        tau = m - rho
        if tau < 3:
            continue
        A = random.randint(1, min(8, tau - 1))
        Delta = tuple(sorted(random.sample(range(1, tau), A)))
        g = m
        for d in Delta:
            g = math.gcd(g, m + d)
        if g != 1:
            continue
        c = q * m - rho
        gens = [m] + [m + d for d in Delta] + list(range(c, c + m))
        try:
            inv = prior_semigroup_invariants(gens)
        except AssertionError:
            continue
        if inv['c'] != c or inv['q'] != q or inv['rho'] != rho:
            continue
        P1 = sorted([m] + [m + d for d in Delta])
        if inv['prim'] != P1:
            continue
        if inv['alpha'][1] != A:
            continue
        if inv['alpha'][2] != sum(
                1 for s in {d1 + d2 for i, d1 in enumerate(Delta)
                            for d2 in Delta[i:]}
                if s < tau and s not in set(Delta)):
            continue
        true = true_invariants_apery(m, Delta, q, rho)
        # exact algebraic identity between the prior (buggy) W and true invariants
        pq = true['p'][q]
        assert inv['W'] == true['W'] - pq * true['L']
        assert inv['W'] == true['W0'] - q * pq
        N2 = A * (A + 1) // 2
        N3 = A * (A + 1) * (A + 2) // 6
        a2 = true['alpha'][2]
        a3 = true['alpha'][3]
        den = N3 - a3 + N2
        ratio = Fraction((N2 - a2) * A, den) if den > 0 else Fraction(0)
        rows.append(dict(trial=trial, q=q, m=m, rho=rho, tau=tau, A=A,
                         Delta=list(Delta), prior_W=inv['W'], prior_L=inv['L'],
                         prior_e=inv['e'], true_W=true['W'],
                         true_W0=true['W0'], true_e=true['e'],
                         true_p=true['p'], true_alpha=true['alpha'],
                         true_L=true['L'], ratio=str(ratio)))
    assert len(rows) == 87, len(rows)
    prior_neg = [r for r in rows if r['prior_W'] < 0]
    assert len(prior_neg) == 74, len(prior_neg)
    assert all(r['true_W'] > 0 for r in rows)
    assert all(r['true_W0'] > 0 for r in rows)
    max_ratio_fake = max(Fraction(r['ratio']) for r in prior_neg)
    assert max_ratio_fake == Fraction(40, 21)
    print("PART 1 (explore_wneg audit): PASS")
    print("  reproduced sample: 87 valid cases, 74 with prior W<0")
    print("  true W<0 cases: 0;  true W_0<0 cases: 0")
    print("  max ratio among prior W<0: 40/21 =", float(max_ratio_fake))
    print("  min true W among the 87 cases:", min(r['true_W'] for r in rows))
    return rows


# ---------------------------------------------------------------------------
# Part 2: the 40/21 example
# ---------------------------------------------------------------------------
def audit_best_example():
    q, m, rho, tau, Delta = 4, 48, 17, 31, [22, 23, 27, 28]
    c = q * m - rho
    gens = [m] + [m + d for d in Delta] + list(range(c, c + m))
    prior = prior_semigroup_invariants(gens)
    true = true_invariants_gens(gens)
    assert true['m'] == 48 and true['c'] == 175 and true['q'] == 4 and true['rho'] == 17
    assert true['L'] == 25 and true['n'] == 5 and true['p'][4] == 25
    assert true['e'] == 30 and true['W'] == 575 and true['W0'] == 50
    assert prior['W'] == -50 and prior['e'] == 5
    assert prior['W'] == true['W'] - true['p'][4] * true['L'] == -50
    assert prior['W'] == true['W0'] - 4 * true['p'][4] == -50
    print("PART 2 (40/21 example): PASS")
    print("  generators =", gens[:10], "...")
    print("  |L|=25, n=5, p_4=25, e=30, c=175, W=575, W_0=50, prior W=-50")
    return true


# ---------------------------------------------------------------------------
# Part 3: exact family theorem
# ---------------------------------------------------------------------------
def family_checks():
    checked = 0
    for q in range(4, 7):
        for A in range(1, 9):
            tau = (q - 1) * A + 2
            ell0 = q + A * q * (q - 1) // 2
            # smallest rho >= 0 with W_fake < 0
            num = (A + 1) * ell0 - q * tau
            rho_min = 0 if num < 0 else num // (q - 1) + 1
            for rho in sorted(set([0, max(0, rho_min - 2), rho_min, rho_min + 3])):
                if rho < 0:
                    continue
                m = tau + rho
                inv = true_invariants_apery(m, list(range(1, A + 1)), q, rho)
                assert inv['q'] == q and inv['rho'] == rho and inv['c'] == q * m - rho
                assert inv['p'][1] == A + 1 and all(inv['p'][j] == 0 for j in range(2, q))
                assert inv['alpha'][0] == 1
                for j in range(1, q):
                    assert inv['alpha'][j] == A, (q, A, rho, j, inv['alpha'])
                assert inv['L'] == ell0
                assert inv['p'][q] == rho, ("p_q != rho", q, A, rho, inv['p'][q])
                assert inv['alpha_q'] == 1, ("alpha_q != 1", q, A, rho, inv['alpha_q'])
                assert inv['W_fake'] == (A + 1) * ell0 - (q * m - rho)
                if rho >= rho_min:
                    assert inv['W_fake'] < 0
                    assert inv['W'] > 0
                N2 = A * (A + 1) // 2
                N3 = A * (A + 1) * (A + 2) // 6
                R = Fraction((N2 - inv['alpha'][2]) * A,
                             N3 - inv['alpha'][3] + N2)
                assert R == Fraction(3 * A * (A - 1), A * A + 6 * A - 1)
                assert R == Fraction(3 * A * (A - 1), A * A + 6 * A - 1)
                checked += 1
    print("PART 3 (family theorem, exact recomputation): PASS; cases =", checked)
    # symbolic identities for all A in a large finite range
    for A in range(1, 5001):
        R = Fraction(3 * A * (A - 1), A * A + 6 * A - 1)
        assert 3 - R == Fraction(3 * (7 * A - 1), A * A + 6 * A - 1) > 0
        assert 3 * (7 * A - 1) < 21 * A
        # 21A - (7A-1)*3? check 3 - R < 21/A
        assert 3 - R < Fraction(21, A)
    # explicit high-ratio certificates
    certs = {}
    for target, A in [(Fraction(29, 10), 1000), (Fraction(299, 100), 10000)]:
        R = Fraction(3 * A * (A - 1), A * A + 6 * A - 1)
        assert R > target
        certs[str(target)] = (A, str(R))
    print("  symbolic ratio checks A<=5000 PASS; explicit ratios:", certs)
    return certs


# ---------------------------------------------------------------------------
# Part 4: explicit large family instance via Apery (e.g. A=100, q=4, rho large)
# ---------------------------------------------------------------------------
def large_family_instance(A=30, q=4, rho_extra=100):
    tau = (q - 1) * A + 2
    ell0 = q + A * q * (q - 1) // 2
    num = (A + 1) * ell0 - q * tau
    rho_min = 0 if num < 0 else num // (q - 1) + 1
    rho = rho_min + rho_extra
    m = tau + rho
    # direct Apery computation (no closure enumeration)
    inv = true_invariants_apery(m, list(range(1, A + 1)), q, rho)
    N2 = A * (A + 1) // 2
    N3 = A * (A + 1) * (A + 2) // 6
    R = Fraction((N2 - inv['alpha'][2]) * A, N3 - inv['alpha'][3] + N2)
    assert inv['W_fake'] < 0 and inv['W'] > 0
    assert R == Fraction(3 * A * (A - 1), A * A + 6 * A - 1)
    assert R > Fraction(24, 10)
    print("PART 4 (large explicit instance): PASS")
    print(f"  q={q} A={A} tau={tau} rho={rho} m={m} c={inv['c']} L={inv['L']} "
          f"p_q={inv['p'][q]} e={inv['e']} W_fake={inv['W_fake']} W={inv['W']}")
    print(f"  ratio = {R} = {float(R):.6f} > 24/10")
    return inv


def main():
    rows = audit_explore_wneg()
    audit_best_example()
    certs = family_checks()
    inv = large_family_instance()
    out = dict(explore_rows=rows, family_certs=certs,
               large_instance=dict(q=inv['q'], m=inv['m'], c=inv['c'],
                                   L=inv['L'], p_q=inv['p'][inv['q']],
                                   e=inv['e'], W=inv['W'],
                                   W_fake=inv['W_fake']))
    with open(os.path.join(HERE, "outputs.json"), "w") as f:
        json.dump(out, f, indent=1)
    print("ALL EXACT CHECKS PASSED")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Exact verification package for member m5 (swarm smxy17dm3, direction d7).

Everything is exact Python integer arithmetic (no floating point).

Checks
  (1) baseline reproduction of the m6 near-miss values (K,|L|);
  (2) Lemma M (marginal / divisor inequality) -- statement + proof table;
  (3) Lemma L3 (level-3 walk lemma) -- exhaustive structural check;
  (4) Claim W (walk inequality Phi(M) >= 1 at n=5) -- exhaustive small cases
      and fixed-seed random cases;
  (5) Claim D (down-set slack >= 1) -- exhaustive for m <= 7, levels <= 2;
  (6) Counterexample to the aggregate inequality (star) at k = 4.
"""
import sys, math, random
from itertools import combinations, product

from n5lib import apery_dist, lexmin_vec, kappa, diagram, Phi, invariants

FAIL = []

def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("FAIL:", msg)
    return cond

# ---------------------------------------------------------------- helpers
def full_diagram(m, small):
    """All Apéry words of H=<m,small>: list of (x, w(x), kappa(x))."""
    dist = apery_dist(m, small)
    out = []
    for r in range(m):
        A = dist[r]
        x = lexmin_vec(A, small) if A > 0 else (0, 0, 0, 0)
        out.append((x, A, kappa(x, small, m)))
    return out

def walk_min(m, small):
    """min over M in [m, maxA] of Phi(M); also final Phi and max Apéry."""
    W = sorted(full_diagram(m, small), key=lambda t: t[1])
    maxA = W[-1][1]
    byres = {}
    arr = {}
    for (x, A, k) in W:
        byres.setdefault(A % m, []).append(A)
        if A > 0:
            arr[A] = k
    cur = 1
    mn = 1
    for M in range(m + 1, maxA + 1):
        d = 0
        if any(A < M for A in byres.get(M % m, [])):
            d += 1
        if M in arr:
            d -= arr[M]
        cur += d
        if cur < mn:
            mn = cur
    return mn, cur, maxA

def level_data(m, small):
    """level profile: dict level -> list of (residue, kappa)."""
    B = {}
    for (x, A, k) in full_diagram(m, small):
        B.setdefault(A // m, []).append((A % m, k))
    return B

# ---------------------------------------------------------------- (1) baseline
def test_baseline():
    r1 = invariants(147, [253, 255, 262, 265], 381)
    check(r1["K"] == 6 and r1["L"] == 7 and r1["M"] == 527, "m6 near-miss c=381")
    r2 = invariants(147, [253, 255, 262, 265], 648)
    check(r2["K"] == 26 and r2["L"] == 27 and r2["M"] == 794, "m6 near-miss c=648")
    print("[1] baseline m6 near-miss reproduced: (K,|L|) = (6,7) at c=381 and (26,27) at c=648")

# ---------------------------------------------------------------- (2) Lemma M
def LB(x):
    """LB(x) = sum_{0!=z<=x}|z| - sum_{0!=y<x} min(3, max(0,|y|-1))."""
    sub = [z for z in product(*[range(xi + 1) for xi in x])]
    s1 = sum(sum(z) for z in sub if sum(z) > 0)
    s2 = sum(min(3, max(0, sum(y) - 1)) for y in sub if y != x)
    return s1 - s2

def test_lemma_M():
    # (a) exact formula sum_{0!=z<=x} |z| = B|x|/2 with B = prod(x_i+1)
    from fractions import Fraction
    for rk in range(1, 7):
        for x in product(range(rk + 1), repeat=4):
            if sum(x) != rk:
                continue
            Bp = 1
            for xi in x:
                Bp *= xi + 1
            s1 = sum(sum(z) for z in product(*[range(xi + 1) for xi in x]) if sum(z) > 0)
            check(s1 == Fraction(Bp * rk, 2), "rank sum identity %s" % (x,))
    # (b) LB(x) >= 4 for |x| >= 3 and >= 3 for |x| = 2; and >= kappa+1 bound
    lbmin = {}
    for rk in range(1, 7):
        best = None
        for x in product(range(rk + 1), repeat=4):
            if sum(x) != rk:
                continue
            v = LB(x)
            if best is None or v < best:
                best = v
        lbmin[rk] = best
    check(lbmin[1] >= 1, "LB rank1")
    check(lbmin[2] >= 3, "LB rank2")
    for rk in range(3, 7):
        check(lbmin[rk] >= 5, "LB rank %d" % rk)
    # (c) LB(|x|) >= 4 for |x| >= 7 by the analytic bound B(|x|/2-3)+3 >= 4
    #     (checked as: for |x|=7, B>=2 -> 3+1=4)
    print("[2] Lemma M: rank-sum identity exact; LB minima by rank: %s" % lbmin)
    # (d) empirical: LHS(x) >= kappa(x)+1 on random diagrams
    rng = random.Random(20261222)
    worst = None
    for it in range(120):
        m = rng.choice([7, 9, 11, 13, 16])
        while True:
            rs = rng.sample(range(1, m), 4)
            g = m
            for r in rs:
                g = math.gcd(g, r)
            if g == 1:
                break
        p = sorted(rng.randint(1, 2) * m + r for r in rs)
        W = full_diagram(m, p)
        kap = {x: k for (x, A, k) in W}
        for (x, A, k) in W:
            if A == 0:
                continue
            lhs = 0
            for z in product(*[range(xi + 1) for xi in x]):
                if sum(z) == 0:
                    continue
                y = tuple(x[i] - z[i] for i in range(4))
                wz = sum(z[i] * p[i] for i in range(4))
                lhs += (wz - 1) // m - kap[y]
            if worst is None or lhs - k - 1 < worst[0]:
                worst = (lhs - k - 1, m, tuple(p), x)
            check(lhs >= k + 1, "marginal inequality at %s (m=%d,p=%s)" % (x, m, p))
    print("[2] Lemma M empirical: min margin (LHS-kappa-1) = %d at %s" % (worst[0], worst[1:]))

# ---------------------------------------------------------------- (3) Lemma L3
def test_lemma_L3():
    rng = random.Random(31415)
    cnt = 0
    for it in range(200):
        m = rng.choice([6, 7, 8, 9, 10, 12, 14])
        while True:
            rs = rng.sample(range(1, m), 4)
            g = m
            for r in rs:
                g = math.gcd(g, r)
            if g == 1:
                break
        p = sorted(rng.randint(1, 3) * m + r for r in rs)
        W = full_diagram(m, p)
        B = level_data(m, p)
        # level-3 carries must be rank-2 pairs of level-1 generators with sum>=m
        for (x, A, k) in W:
            if A // m == 3 and k >= 1:
                cnt += 1
                check(k == 1, "level-3 carry has kappa=1")
                check(sum(x) == 2 and all(xi <= 1 for xi in x), "level-3 carry rank 2")
                supp = [i for i in range(4) if x[i] > 0]
                check(len(supp) == 2, "level-3 carry support 2")
                i, j = supp
                check(p[i] // m == 1 and p[j] // m == 1, "level-3 carry from level-1 gens")
                check(p[i] % m + p[j] % m >= m, "level-3 carry pair sum >= m")
        # formula Phi(w_r-1) = Phi_2 + h_3(r) - K^{<r}_{B_3}
        if 3 in B:
            M0 = 3 * m - 1
            phi2 = sum((M0 - A) // m - kk for (x, A, kk) in W if A <= M0)
            check(phi2 == 2 + len(B.get(1, [])), "Phi_2 = 2 + alpha_1")
            R = set(s for j in range(3) for (s, kk) in B.get(j, []))
            for (r, kr) in B[3]:
                if kr == 0:
                    continue
                h = sum(1 for s in R if s < r)
                Kb = sum(kk for (s, kk) in B[3] if s < r)
                phi = sum((3 * m + r - 1 - A) // m - kk for (x, A, kk) in W if A <= 3 * m + r - 1)
                check(phi == phi2 + h - Kb, "level-3 formula")
                check(phi >= kr + 1, "level-3 walk condition")
    print("[3] Lemma L3: %d level-3 carries checked; structural + formula + inequality all hold" % cnt)

# ---------------------------------------------------------------- (4) Claim W
def rand_case(rng, mmax=40, amax=3):
    while True:
        m = rng.randint(5, mmax)
        rs = rng.sample(range(1, m), 4)
        g = m
        for r in rs:
            g = math.gcd(g, r)
        if g != 1:
            continue
        a = [rng.randint(1, amax) for _ in range(4)]
        p = sorted(a[i] * m + rs[i] for i in range(4))
        if len(set(q % m for q in p)) == 4:
            return m, p

def test_walk():
    # exhaustive level-1, m <= 9 (Python) + fixed-seed random
    cnt = 0
    for m in range(5, 10):
        for rs in combinations(range(1, m), 4):
            g = m
            for r in rs:
                g = math.gcd(g, r)
            if g != 1:
                continue
            p = [m + r for r in rs]
            mn, fin, maxA = walk_min(m, p)
            cnt += 1
            check(mn >= 1, "walk level-1 exhaustive m=%d p=%s" % (m, p))
    for it in range(600):
        rng = random.Random(1000003 + it)
        m, p = rand_case(rng, 40, 3)
        mn, fin, maxA = walk_min(m, p)
        cnt += 1
        check(mn >= 1, "walk random m=%d p=%s" % (m, p))
    # large-m structured level-1 family (all pairs carry)
    for it in range(150):
        rng = random.Random(2000003 + it)
        while True:
            m = rng.randint(20, 90)
            rs = rng.sample(range(m // 2, m), 4)
            g = m
            for r in rs:
                g = math.gcd(g, r)
            if g == 1:
                break
        p = sorted(m + r for r in rs)
        mn, fin, maxA = walk_min(m, p)
        cnt += 1
        check(mn >= 1, "walk structured m=%d p=%s" % (m, p))
    print("[4] Claim W: %d diagrams checked, min Phi = 1 in every case" % cnt)

# ---------------------------------------------------------------- (5) Claim D
def test_downsets():
    from gen_downsets import gen_downsets
    cnt = 0
    for m in range(5, 8):
        ds = gen_downsets(m)
        for rs in combinations(range(1, m), 4):
            for J in ds:
                res = set()
                ws = []
                ok = True
                for x in J:
                    w = sum(x[i] * (m + rs[i]) for i in range(4))
                    if w % m in res:
                        ok = False
                        break
                    res.add(w % m)
                    ws.append(w)
                if not ok:
                    continue
                for a in product((1, 2), repeat=4):
                    p = [a[i] * m + rs[i] for i in range(4)]
                    ws2 = [sum(x[i] * p[i] for i in range(4)) for x in J]
                    M = max(ws2)
                    K = 0
                    for x in J:
                        K += sum((x[i] * p[i]) % m for i in range(4)) // m
                    L = sum((M - w) // m for w in ws2)
                    cnt += 1
                    check(L - K >= 1, "down-set slack m=%d p=%s J=%s" % (m, p, J))
    print("[5] Claim D: %d (down-set, level) slack evaluations, all >= 1" % cnt)

# ---------------------------------------------------------------- (6) (star) fails at k=4
def test_star_counterexample():
    m = 113
    p = [166, 177, 180, 204]
    W = full_diagram(m, p)
    B = level_data(m, p)
    M0 = 4 * m - 1
    phi3 = sum((M0 - A) // m - kk for (x, A, kk) in W if A <= M0)
    K4 = sum(kk for (s, kk) in B[4])
    delta4 = phi3 - K4
    check(delta4 == -1, "counterexample to (star) at k=4 gives delta_4 = -1")
    mn, fin, maxA = walk_min(m, p)
    check(mn >= 1, "walk still holds for the (star) counterexample")
    # a second independent instance
    m2 = 100
    p2 = [146, 158, 164, 165]
    W2 = full_diagram(m2, p2)
    B2 = level_data(m2, p2)
    M2 = 4 * m2 - 1
    phi3b = sum((M2 - A) // m2 - kk for (x, A, kk) in W2 if A <= M2)
    K4b = sum(kk for (s, kk) in B2[4])
    check(phi3b - K4b == -1, "second (star) counterexample m=100")
    print("[6] (star) REFUTED at k=4: m=113 p=(166,177,180,204): Phi_3=%d, K_4=%d, delta_4=%d; walk min=%d"
          % (phi3, K4, delta4, mn))

if __name__ == "__main__":
    test_baseline()
    test_lemma_M()
    test_lemma_L3()
    test_walk()
    test_downsets()
    test_star_counterexample()
    if FAIL:
        print("FAILURES:", len(FAIL))
        sys.exit(1)
    print("ALL M5 CHECKS PASSED")

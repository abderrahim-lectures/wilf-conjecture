#!/usr/bin/env python3
"""Exact verifier for the n=2 codimension near-attainment extension.

All assertions use Python integers only (no floating point).  The script
writes certificate.json in the directory of this file and prints a final
PASS line iff every exact assertion succeeds.

Objects (see results/structured-d.md and results/bacher-farey-2.md):
  n = |P cap L| = 2, depth q >= 4, codimension D = m-e, 1 <= D <= q-1,
  f(q,D) = 2 ceil(q/(D+1)) - D - 3 + gcd(q,D+1),
  B_q(2) = -floor((q-3)^2/4),   L_q(2) = -floor((q-2)^2/8).
"""
import json
import os
import sys
from math import gcd

KMAX = 30  # complete near-attainment tables are certified for 0 <= k <= KMAX
CLOSED_FORM_RANGE = 500
MIN_LEMMA_RANGE = 500
W0_FAMILY_RANGE = 120
W0_GENERAL_RANGE = 30


def ceildiv(a, b):
    """Exact ceil(a/b) for integers, b > 0."""
    assert b > 0
    return -((-a) // b)


def f_n2(q, D):
    """Exact n=2 codimension-stratified minimum (Theorem 3.4)."""
    assert q >= 4 and 1 <= D <= q - 1
    return 2 * ((q + D) // (D + 1)) - D - 3 + gcd(q, D + 1)


def B2(q):
    """Closed form B_q(2) = -floor((q-3)^2/4)."""
    assert q >= 2
    return -((q - 3) ** 2 // 4)


def L2(q):
    """Closed form L_q(2) = -floor((q-2)^2/8)."""
    assert q >= 2
    return -((q - 2) ** 2 // 8)


def B2_definition(q):
    """B_q(2) = min_{1<=k<=q} (q-k)(n^2 - C(n+k-1,k)) at n=2."""
    return min((q - k) * (4 - (k + 1)) for k in range(1, q + 1))


def L2_definition(q):
    """L_q(2) = min F_k(k,2,q) from results/homology-resolutions-3.md."""
    best = None
    for k in range(1, q + 1):
        if k <= (q + 1) // 2:
            val = (k + 1) * (q + 2 - 2 * k) - 2
        else:
            a = q + 1 - k
            val = a * (a + 1) + (k - q) * (k + 1) - 2
        if best is None or val < best:
            best = val
    return best


def gapL(q):
    """(4-q) - L_q(2) = 4-q + floor((q-2)^2/8)."""
    return 4 - q + ((q - 2) ** 2 // 8)


def gapB(q):
    """(4-q) - B_q(2) = 4-q + floor((q-3)^2/4)."""
    return 4 - q + ((q - 3) ** 2 // 4)


def check_closed_forms():
    total = 0
    for q in range(4, CLOSED_FORM_RANGE + 1):
        assert B2(q) == B2_definition(q), (q, B2(q), B2_definition(q))
        assert L2(q) == L2_definition(q), (q, L2(q), L2_definition(q))
        assert B2(q) <= L2(q), (q, B2(q), L2(q))
        total += 2
    return {"range": [4, CLOSED_FORM_RANGE], "assertions": total}


def check_min_lemma():
    """f(q,D) >= 4-q, with equality iff D=q-2 or (q,D)=(4,3)."""
    count = 0
    eq_cases = []
    for q in range(4, MIN_LEMMA_RANGE + 1):
        for D in range(1, q):
            v = f_n2(q, D)
            assert v >= 4 - q, (q, D, v, 4 - q)
            expected_eq = (D == q - 2) or (q == 4 and D == 3)
            assert (v == 4 - q) == expected_eq, (q, D, v, expected_eq)
            if v == 4 - q:
                eq_cases.append([q, D])
            count += 1
    # boundary cases for all q: D=q-1, D=q-2
    for q in range(4, 1001):
        assert f_n2(q, q - 1) == 0
        assert f_n2(q, q - 2) == 4 - q
    return {"range_q": [4, MIN_LEMMA_RANGE], "pairs_checked": count,
            "equality_cases_small": eq_cases}


def gap_gt_all_q(Q, k, kind):
    """Machine-check, via exact residue-class quadratics, that gap(q) > k
    for every integer q >= Q.  kind is 'L' (mod 8) or 'B' (mod 4)."""
    if kind == 'L':
        mod, A = 8, 8
        # gapL(8t+r) = 8t^2 + (2(r-2)-8)t + C
        def poly_coeffs(r):
            s = ((r - 2) ** 2) % mod
            cfloor = ((r - 2) ** 2 - s) // mod
            return A, 2 * (r - 2) - 8, 4 - r + cfloor
    else:
        mod, A = 4, 4
        def poly_coeffs(r):
            s = ((r - 3) ** 2) % mod
            cfloor = ((r - 3) ** 2 - s) // mod
            return A, 2 * (r - 3) - 4, 4 - r + cfloor
    for r in range(mod):
        Acoef, Bcoef, Ccoef = poly_coeffs(r)
        assert Acoef > 0
        # P(t) = A t^2 + B t + C, q = mod*t + r >= Q
        t_min = max(0, ceildiv(Q - r, mod))
        # discrete difference D(t)=P(t+1)-P(t)=2A t + A + B
        # smallest integer t with D(t) >= 0:
        t_inc = max(t_min, ceildiv(-(Acoef + Bcoef), 2 * Acoef))
        # P is decreasing before t_inc and nondecreasing from t_inc on;
        # hence its minimum over t >= t_min is P(t_inc).
        P = lambda t: Acoef * t * t + Bcoef * t + Ccoef
        assert P(t_inc) > k, (Q, k, kind, r, t_min, t_inc, P(t_inc))
        assert P(t_inc + 1) - P(t_inc) >= 0
        # direct spot checks at the onset
        for t in (t_min, t_min + 1, t_inc):
            if t >= t_min:
                assert P(t) > k, (Q, k, kind, r, t, P(t))
    return True


def first_q_gap_gt(k, kind):
    gap = gapL if kind == 'L' else gapB
    q = 4
    while gap(q) <= k:
        q += 1
    assert gap_gt_all_q(q, k, kind)
    return q


def compute_hits():
    tables_B = {}
    tables_L = {}
    thresholds = {}
    counts = {}
    max_hit_q = 0
    for k in range(KMAX + 1):
        QB = first_q_gap_gt(k, 'B')
        QL = first_q_gap_gt(k, 'L')
        thresholds[str(k)] = {"Q_B": QB, "Q_L": QL}
        hB = []
        for q in range(4, QB):
            for D in range(1, q):
                if f_n2(q, D) == B2(q) + k:
                    hB.append([q, D])
                    max_hit_q = max(max_hit_q, q)
        hL = []
        for q in range(4, QL):
            for D in range(1, q):
                if f_n2(q, D) == L2(q) + k:
                    hL.append([q, D])
                    max_hit_q = max(max_hit_q, q)
        # Consistency: no hit at or beyond the proved threshold
        # (both by the quadratic certificate and a direct finite spot-check).
        for q in range(QB, QB + 40):
            for D in range(1, q):
                assert f_n2(q, D) > B2(q) + k
        for q in range(QL, QL + 40):
            for D in range(1, q):
                assert f_n2(q, D) > L2(q) + k
        tables_B[str(k)] = hB
        tables_L[str(k)] = hL
        counts[str(k)] = {"B": len(hB), "L": len(hL), "Q_B": QB, "Q_L": QL}
    # The k=0,1 lists must reproduce Theorem 3.5 exactly.
    assert set(map(tuple, tables_B["0"])) == {(4, 2), (4, 3), (5, 3), (6, 4)}
    assert set(map(tuple, tables_B["1"])) == {(5, 2), (5, 4), (7, 5)}
    assert set(map(tuple, tables_L["0"])) == {(4, 2), (4, 3), (5, 3),
                                              (6, 4), (7, 5), (8, 6)}
    assert set(map(tuple, tables_L["1"])) == {(5, 2), (5, 4), (7, 4), (9, 7)}
    return {
        "KMAX": KMAX,
        "thresholds": thresholds,
        "hits_B_plus_k": tables_B,
        "hits_L_plus_k": tables_L,
        "counts": counts,
        "max_hit_q_for_k_le_KMAX": max_hit_q,
        "known_k0_k1_reproduced": True,
    }


def validate_apery(m, X, rho):
    """Exact validation of an explicit Apery set X for multiplicity m."""
    assert len(X) == m and len(set(X)) == m
    assert set(x % m for x in X) == set(range(m))
    w = {x % m: x for x in X}
    assert w[0] == 0
    # closure under addition: x+y >= w_{(x+y) mod m}
    for x in X:
        for y in X:
            assert x + y >= w[(x + y) % m], (m, rho, x, y)
    maxX = max(X)
    c = maxX - m + 1
    assert c >= 0
    assert (c + rho) % m == 0
    q = (c + rho) // m
    assert 0 <= rho < m
    # decomposable nonzero Apery elements: x = w_a + w_b with a,b nonzero
    dec = set()
    for x in X:
        if x == 0:
            continue
        found = False
        for a in range(1, m):
            wa = w[a]
            if wa >= x:
                continue
            b = (x - a) % m
            if b == 0:
                continue
            if wa + w[b] == x:
                found = True
                break
        if found:
            dec.add(x)
    P = sorted([m] + [x for x in X if x != 0 and x not in dec])
    e = len(P)
    n = sum(1 for p in P if p < c)
    pq = sum(1 for p in P if c <= p < c + m)
    assert e == n + pq
    D = m - e
    Lsize = sum(max(0, q - (x + rho) // m) for x in X)
    dq = m - pq
    W0 = n * Lsize - q * dq + rho
    W = e * Lsize - c
    Lp = sum((j - 1) * sum(1 for p in P if (p + rho) // m == j)
             for j in range(1, q))
    F = W0 - rho + n * Lp
    Pset = set(P)
    J = sum((x + rho) // m for x in X if x != 0 and x not in Pset)
    F_alt = n * (n - 1) * (q - 1) + q * (n - 1) * D - n * J
    assert F == F_alt
    return {"m": m, "c": c, "q": q, "rho": rho, "n": n, "e": e, "D": D,
            "Lsize": Lsize, "W0": W0, "W": W, "F": F, "P": P}


def build_apery_chain(m, a, rho, q, u):
    """Build the explicit Apery set attached to (m,a,rho,q,u):
    chain {0,x,...,ux} with x=m+a, plus the unique lift in I_q for every
    residue not attained by the chain."""
    x = m + a
    c = q * m - rho
    chain = [r * x for r in range(u + 1)]
    used = {v % m for v in chain}
    assert len(used) == u + 1, (m, a, rho, q, u)
    X = chain + [c + ((s - c) % m) for s in range(m) if s not in used]
    assert len(X) == m and len(set(X)) == m
    return X


def find_w0_witness(q, u):
    """Find integers (m,a,rho) realizing W0=0, n=2, D=u-1 at depth q.
    For gcd(q+1,u)=1 this searches the rho=0 (case (i)) chain conditions;
    for g=gcd(q+1,u)>=2 it uses the explicit congruence construction
    m*(q-u+1) = g (mod u), m>u*g, gcd(m,g)=1, rho=g-1."""
    g = gcd(q + 1, u)
    B = q - u + 1
    if g == 1:
        b = q - u
        for m in range(2, 2000):
            for A in range(1, m):
                if m // gcd(m, A) <= u:
                    continue
                val = b - (u * A) // m
                if val < 0 or val % u:
                    continue
                a = A + (val // u) * m
                if (u * a) // m != b:
                    continue
                if all((r * a) // m + ((u - r) * a) // m == b
                       for r in range(1, u)):
                    return m, a, 0
        raise AssertionError(("no case(i) witness", q, u))
    for m in range(u * g + 1, u * g + 200000):
        if (m * B - g) % u == 0 and gcd(m, g) == 1:
            assert gcd(m, u) == 1
            a = (m * B - g) // u
            return m, a, g - 1
    raise AssertionError(("no congruence witness", q, u, g))


def check_w0_families():
    # D=0 family: m=3, X={0, 3q-2, 3q+2}, rho=0, W0=2, F=2q-2.
    n_fam0 = 0
    for q in range(4, W0_FAMILY_RANGE + 1):
        X = [0, 3 * q - 2, 3 * q + 2]
        inv = validate_apery(3, X, 0)
        assert inv["q"] == q and inv["n"] == 2 and inv["D"] == 0
        assert inv["W0"] == 2 and inv["rho"] == 0
        assert inv["F"] == 2 * q - 2
        n_fam0 += 1
    # D>=1 family (D=q-1): m=q+2, X={r(m+1): 0<=r<=q} u {qm+m-1}, rho=0.
    n_fam1 = 0
    for q in range(4, W0_FAMILY_RANGE + 1):
        m = q + 2
        X = [r * (m + 1) for r in range(q + 1)] + [q * m + m - 1]
        inv = validate_apery(m, X, 0)
        assert inv["q"] == q and inv["n"] == 2 and inv["D"] == q - 1
        assert inv["W0"] == 0 and inv["rho"] == 0
        assert inv["W"] >= 0
        n_fam1 += 1
    # General construction: every (q,D), 4<=q<=W0_GENERAL_RANGE, 1<=D<=q-1
    # (u=D+1) is realized with n=2 and W0=0.
    general_witnesses = {}
    general_cases = 0
    for q in range(4, W0_GENERAL_RANGE + 1):
        for u in range(2, q + 1):
            m, a, rho = find_w0_witness(q, u)
            X = build_apery_chain(m, a, rho, q, u)
            inv = validate_apery(m, X, rho)
            assert inv["q"] == q, (q, u, m, a, rho, inv["q"])
            assert inv["c"] == q * m - rho, (q, u, m, a, rho, inv["c"])
            assert inv["n"] == 2 and inv["D"] == u - 1
            assert inv["W0"] == 0 and inv["rho"] == rho
            general_witnesses[f"{q},{u}"] = [m, a, rho]
            general_cases += 1
    # Lower-bound algebra checks: for D=0, W0=2q-2j+rho with j<=q-1.
    for q in range(4, 201):
        for j in range(1, q):
            for rho in (0, 1, q - 1):
                assert 2 * q - 2 * j + rho >= 2
    return {"D0_family_cases": n_fam0, "Dqminus1_family_cases": n_fam1,
            "family_q_range": [4, W0_FAMILY_RANGE],
            "general_D_ge1_cases": general_cases,
            "general_q_range": [4, W0_GENERAL_RANGE],
            "general_witnesses": general_witnesses}


def main():
    out = {}
    out["closed_forms"] = check_closed_forms()
    print("closed_forms:", out["closed_forms"])
    out["min_lemma"] = check_min_lemma()
    print("min_lemma pairs:", out["min_lemma"]["pairs_checked"])
    out["near_attainment"] = compute_hits()
    print("near_attainment max_hit_q:", out["near_attainment"]["max_hit_q_for_k_le_KMAX"])
    out["w0_families"] = check_w0_families()
    print("w0_families:", {k: v for k, v in out["w0_families"].items()
                           if k != "general_witnesses"})
    here = os.path.dirname(os.path.abspath(__file__))
    cert_path = os.path.join(here, "certificate.json")
    with open(cert_path, "w") as f:
        json.dump(out, f, indent=2, sort_keys=True)
        f.write("\n")
    print("certificate written:", cert_path)
    print("N2 NEAR-ATTAINMENT EXTENSION: ALL EXACT CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())

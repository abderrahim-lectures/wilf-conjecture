#!/usr/bin/env python3
"""Exact certificates and verifier for support-{1,2} profile-(1,b) extremal families.

Two families are certified (all arithmetic integer/Fraction; no floats):

(A) Base (saturated) family: for every q>=4 and 1<=b<=4 there is a numerical
    semigroup S with profile p=(1,b,0,...,0), support {1,2}, and
        W_0(S) - rho(S) = (b+1) - C(b+q-1, b).
    The construction below uses rho = m-2, offsets u_i = (2q+1)(q+1)^(i-1),
    and m the least prime above max((q-1)u_b+2(q-1), C(b+q-1,b)+1).

(B) Floor-window (slope) families: explicit collision-free semigroups whose
    Apéry r-sums occupy the levels floor(s r + alpha) for a rational pair
    (s,alpha) in the chamber 2 <= s+alpha < 3.  These beat the base family
    when the floor sequence has a level skip, e.g. q=11,b=3 gives -296 < -282,
    q=11,b=4 gives -1075, q=12,b=5 gives -4488.

The verification is algebraic and exhaustive over all B-multisets of size 0..q:
it proves conductor, profile, Apéry distinctness/levels, and computes every
invariant from the definitions.  No floating point is used in any assertion.

Usage: python3 research/corrected-q1112/verify_support12_profiles.py
"""
from math import comb, isqrt
import json, os, sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
CERT_PATH = os.path.join(ROOT, "research", "corrected-q1112", "certs", "support12_profiles.json")
CHECKS = 0

def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True

def next_prime(n):
    x = max(2, n)
    while not is_prime(x):
        x += 1
    return x

def compositions(b, r):
    """All weak compositions of r into b parts (multisets of b types)."""
    res = []
    def gen(i, rem, cur):
        if i == b - 1:
            cur.append(rem); res.append(tuple(cur)); cur.pop(); return
        for x in range(rem + 1):
            cur.append(x); gen(i + 1, rem - x, cur); cur.pop()
    gen(0, r, [])
    return res

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def check_semigroup(q, b, m, rho, us, target_levels=None):
    """Exhaustive exact check of S = <m, B_1..B_b> U [c,inf).

    B_i = 2m - rho + u_i, c = q m - rho.
    Returns an exact certificate dict, or raises AssertionError.
    """
    check(q >= 4 and b >= 1, "parameters")
    check(0 <= rho <= m - 2, "0<=rho<=m-2")
    check(len(us) == b and len(set(us)) == b, "distinct offsets")
    check(all(0 <= u < m for u in us) and sorted(us) == list(us), "0<=u_1<...<u_b<m")
    check(all(u < rho for u in us), "B_i < 2m (primitives)")
    c = q * m - rho
    B = [2 * m - rho + u for u in us]
    assert all(m < x < c for x in B), "B in (m,c)"
    # Exhaustive multiset enumeration of B-sums of size 0..q.
    # Any element of <m,B> below c+m has a representation with r <= q B-summands:
    # r >= q+1 gives sum >= (q+1)(2m-rho) > c+m.
    included = {}  # residue -> (value, r, level)
    level_counts = {}  # level -> count of included B-sums (r>=1)
    cminus_member = False
    for r in range(0, q + 1):
        for comp in compositions(b, r):
            x = sum(comp[i] * B[i] for i in range(b)) if b else 0
            if x <= c - 1 and x % m == (c - 1) % m:
                cminus_member = True
            if x >= c + m:
                continue
            lev = (x + rho) // m
            check(lev <= q, "value below c+m has level <= q")
            if r == q:
                # impossible as proved in report; guard
                check(False, "unexpected degree-q Apéry sum")
            # 0 is represented only by r=0
            if r == 0:
                check(x == 0 and lev == 0, "zero Apéry")
                continue
            if target_levels is not None and r < q:
                check(lev == target_levels[r - 1],
                      "target level mismatch r=%d: got %d expected %d" % (r, lev, target_levels[r - 1]))
            res = x % m
            check(res not in included, "duplicate residue among B-sums")
            included[res] = (x, r, lev)
            level_counts[lev] = level_counts.get(lev, 0) + 1
    check(not cminus_member, "c-1 not in S")
    # Profile: m is level 1; B_i are exactly the level-2 Apéry sums, all primitive.
    check(level_counts.get(1, 0) == 0, "no non-m level1 elements")
    check(level_counts.get(2, 0) == b, "all b B-elements in level 2, no others")
    # Every included r>=1 is a B-sum; included r=1 are the B_i; all r>=2 decomposable.
    num_included = sum(level_counts.values())  # r>=1
    D = 1 + num_included  # includes 0
    check(D <= m, "d_q <= m")
    p_q = m - D
    # alpha: alpha_0=1, alpha_1=0, alpha_j=level_counts[j] for 2<=j<=q-1,
    # alpha_q=level_counts[q] (decomposable top level; p_q are the remaining residues).
    alpha = [0] * (q + 1)
    alpha[0] = 1
    alpha[1] = 0
    for j in range(2, q + 1):
        alpha[j] = level_counts.get(j, 0)
    check(sum(alpha) == D, "sum alpha = D")
    Lsize = sum((q - j) * alpha[j] for j in range(q))
    n = b + 1
    W0 = n * Lsize - q * D + rho
    W = (n + p_q) * Lsize - c
    # Profile vector p_1..p_{q-1}: p1=1, p2=b, rest 0.
    prof = [1, b] + [0] * (q - 3)
    return dict(q=q, b=b, n=n, profile=prof, m=m, rho=rho, c=c,
                generators=[m] + B, offsets=us, B=B, d_q=D, p_q=p_q,
                alpha=alpha, L=Lsize, W0=W0, W=W, W0_minus_rho=W0 - rho,
                levels={str(k): v for k, v in sorted(level_counts.items())})

def build_base(q, b):
    """Closed base-family construction attaining (b+1) - C(b+q-1,b)."""
    L = 2 * q + 1
    M = q + 1
    us = [L * (M ** i) for i in range(b)]
    D = C(b + q - 1, b)
    lb = max((q - 1) * us[-1] + 2 * (q - 1), D + 1, us[-1] + 3)
    m = next_prime(lb)
    rho = m - 2
    levels = [r + 1 for r in range(1, q)]  # r -> r+1
    cert = check_semigroup(q, b, m, rho, us, levels)
    target = (b + 1) - D
    check(cert["W0_minus_rho"] == target, "base family formula")
    check(cert["d_q"] == D, "base family d_q")
    check(cert["L"] == 1 + C(b + q - 1, b + 1), "base family |L|")
    return cert

def main():
    certs = []
    # (A) base family q=4..12, b=1..4
    for q in range(4, 13):
        for b in range(1, 5):
            certs.append(dict(kind="base", **build_base(q, b)))
    print("A: base family certified for q=4..12, b=1..4 (%d witnesses); formula W0-rho=(b+1)-C(b+q-1,b)" % len(certs))
    # (B) explicit floor-window witnesses (found by exact rational chamber search;
    #     every assertion below is exact integer arithmetic)
    gems = [
        # (q, b, m, rho, offsets, target_levels, expected W0-rho)
        (10, 3, 193624, 193527, [19244, 19289, 19385], [2,3,4,5,6,7,8,9,10], -216),
        (11, 3, 104004, 103849, [22070, 22333, 22541], [2,3,4,5,7,8,9,10,11,13], -296),
        (10, 4, 112406, 112346, [11219, 11556, 11572, 11644], [2,3,4,5,6,7,8,9,10], -710),
        (11, 4, 120124, 119944, [25568, 25686, 25800, 25833], [2,3,4,5,7,8,9,10,11,13], -1075),
        (12, 4, 184775, 166297, [18458, 18737, 18791, 18850], [2,3,4,5,6,8,9,10,11,12,14], -1367),
        (11, 5, 192101, 191809, [40856, 40947, 41103, 41372, 41386], [2,3,4,5,7,8,9,10,11,13], -3242),
        (12, 5, 10643245, 9578916, [1064325, 1064337, 1064493, 1066521, 1092885], [2,3,4,5,6,8,9,10,11,12,14], -4488),
        (13, 3, 147967, 147892, [26005, 26047, 26121], [2,3,4,5,6,8,9,10,11,12,13,15], -500),
        (13, 2, 154491, 154449, [27230, 27243], [2,3,4,5,6,8,9,10,11,12,13,15], -90),
    ]
    gem_certs = []
    for q, b, m, rho, us, levels, exp in gems:
        cert = check_semigroup(q, b, m, rho, us, levels)
        check(cert["W0_minus_rho"] == exp, "gem target %s" % ((q, b, exp),))
        gem_certs.append(dict(kind="floor_window", **cert))
        print("  gem q=%d b=%d n=%d m=%d profile=(1,%d,0^%d) W0-rho=%d d_q=%d |L|=%d"
              % (q, b, b + 1, m, b, q - 3, cert["W0_minus_rho"], cert["d_q"], cert["L"]))
    certs.extend(gem_certs)
    print("B: %d floor-window witnesses certified exactly (all levels/residues/conductor)." % len(gem_certs))
    # Explicit refutation of the naive "always full saturation" formula at (q,b)=(11,3):
    base_formula = 4 - C(13, 3)  # 4 - 286 = -282
    check(gem_certs[1]["W0_minus_rho"] == -296 < base_formula, "refutes full-saturation lower bound")
    print("C: full-saturation formula fails at q=11,b=3: achieved -296 < -282 = 4-C(13,3).")
    # Save certificate JSON (exact integers)
    os.makedirs(os.path.dirname(CERT_PATH), exist_ok=True)
    with open(CERT_PATH, "w") as fh:
        json.dump({"checks": CHECKS, "certificates": certs}, fh, indent=1, sort_keys=True)
    print("Saved %d exact certificates to %s" % (len(certs), CERT_PATH))
    print("ALL SUPPORT-{1,2} PROFILE CERTIFICATES VERIFIED EXACTLY (%d checks)" % CHECKS)

if __name__ == "__main__":
    main()

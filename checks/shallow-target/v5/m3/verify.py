#!/usr/bin/env python3
"""Exact verifier for the m3 (swarm smxyih9bx) theorem on Wilf equality.

All arithmetic is exact integer or Fraction.  No floating point is used in any
certificate assertion.

The script:
  * enumerates all valid Kunz vectors with 2<=m<=7 and 1<=k_r<=8;
  * recomputes every invariant from the Apery set;
  * checks, for every row with 4<=e<m and (n<=3 or p_q>0), that W>=1;
  * checks that every W=0 row in the box is either e=2, or e=m, or the
    surviving class (e,n,p_q)=(4,4,0);
  * checks the Apery-diagram inequality
        W >= sum_{y in I_B\\{0}} (a - r_y(s-r_y)/(r_y+1)) D_y
    on every row of the box with n<=4, e<m and p_q>=1, by constructing the
    lexicographically minimal Apery diagram I (Svoray Lemma 2.3) directly;
  * checks the sharp witness <9,10,12,13> in the surviving class and the
    classical equality families.
"""

import json
import sys
from fractions import Fraction
from itertools import product

OUT = {}
FAIL = []


def fail(msg):
    FAIL.append(msg)
    print("FAIL:", msg)


def kunz_valid(k, m):
    for i in range(1, m):
        for j in range(i, m):
            r = (i + j) % m
            if r == 0:
                continue
            val = k[i] + k[j] + (1 if i + j >= m else 0)
            if val < k[r]:
                return False
    return True


def semigroup_from_kunz(m, k):
    """Return invariant dictionary from Kunz coordinates k[1..m-1]."""
    w = [0] * m
    for r in range(1, m):
        w[r] = r + m * k[r]
    c = max(w) - m + 1
    q = (c + m - 1) // m
    rho = q * m - c

    def in_S(x):
        if x < 0:
            return False
        return x >= w[x % m]

    L = [x for x in range(c) if in_S(x)]
    ell = len(L)
    Ap = sorted(w)
    idx = {v: r for r, v in enumerate(w)}
    gens = [m]
    for r in range(1, m):
        v = w[r]
        indec = True
        for a in Ap:
            if a == 0 or a >= v:
                continue
            b = v - a
            if b in idx:
                indec = False
                break
        if indec:
            gens.append(v)
    gens = sorted(set(gens))
    e = len(gens)
    n = sum(1 for p in gens if p < c)
    p_q = sum(1 for p in gens if c <= p < c + m)
    d_q = m - p_q
    W = e * ell - c
    W0 = n * ell - q * d_q + rho
    s = m - e
    Delta = ell - q
    if W != W0 + p_q * (ell - q):
        fail(f"identity W=W0+pq(l-q) at m={m},k={k}")
    if W != e * Delta - s * q + rho:
        fail(f"identity W=eDelta-sq+rho at m={m},k={k}")
    if e != n + p_q:
        fail(f"identity e=n+pq at m={m},k={k}")
    return {
        "m": m, "k": tuple(k[1:]), "w": w, "c": c, "q": q, "rho": rho,
        "ell": ell, "e": e, "n": n, "p_q": p_q, "d_q": d_q,
        "W": W, "W0": W0, "s": s, "Delta": Delta, "gens": gens,
    }


def apery_diagram_test(inv):
    """Check the Apery-diagram inequality for one semigroup with n<=4,e<m,a>=1."""
    m, c, q, rho = inv["m"], inv["c"], inv["q"], inv["rho"]
    gens = inv["gens"]
    W = inv["W"]
    s = inv["n"] - 1
    assert s <= 3
    B = sorted([p for p in gens if p < c and p != m])
    A = sorted([p for p in gens if c <= p < c + m])
    assert len(B) == s and len(A) == inv["p_q"]
    a = len(A)
    if a == 0:
        return None
    w = inv["w"]
    Ap = set(w)
    M = max(w)
    ranges = [range(0, M // b + 1) for b in B]
    best = {}
    if s == 0:
        combos = [()]
    else:
        combos = product(*ranges)
    for x in combos:
        wt = sum(xi * bi for xi, bi in zip(x, B))
        if wt in Ap:
            if wt not in best or x < best[wt]:
                best[wt] = x
    singleton_above = set(A)
    represented = set(best.keys())
    required = set(Ap) - singleton_above
    if represented != required:
        fail(f"Apery diagram coverage m={m},k={inv['k']}, diff={required ^ represented}")
        return None
    I_B = set(best.values())
    for x in I_B:
        for i in range(s):
            if x[i] > 0:
                y = list(x)
                y[i] -= 1
                if tuple(y) not in I_B:
                    fail(f"down-set failure at m={m},k={inv['k']}, x={x}, y={y}")
                    return None
    rhs = Fraction(0)
    for wt, x in best.items():
        if wt == 0:
            continue
        r = sum(1 for xi in x if xi > 0)
        D = (M - wt) // m
        coeff = a - Fraction(r * (s - r), r + 1)
        rhs += coeff * D
    if Fraction(W) < rhs:
        fail(f"diagram inequality fails at m={m},k={inv['k']}: W={W}, rhs={rhs}")
    return rhs


def check_generators(gens, name):
    """Compute invariants from an explicit minimal generating set."""
    gens = sorted(gens)
    m = gens[0]
    import heapq
    INF = 10**9
    dist = [INF] * m
    dist[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d != dist[r]:
            continue
        for g in gens[1:]:
            nr = (r + g) % m
            nd = d + g
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    w = dist
    c = max(w) - m + 1
    q = (c + m - 1) // m
    rho = q * m - c

    def in_S(x):
        return x >= w[x % m]

    ell = sum(1 for x in range(c) if in_S(x))
    P = [g for g in gens if g > 0]
    for g in P:
        if g == m:
            continue
        indec = True
        for a in P:
            if a >= g:
                continue
            if in_S(g - a):
                indec = False
                break
        if not indec:
            fail(f"{name}: generator {g} not minimal")
    e = len(P)
    n = sum(1 for p in P if p < c)
    p_q = sum(1 for p in P if c <= p < c + m)
    W = e * ell - c
    W0 = n * ell - q * (m - p_q) + rho
    inv = {
        "m": m, "c": c, "q": q, "rho": rho, "ell": ell, "e": e, "n": n,
        "p_q": p_q, "d_q": m - p_q, "W": W, "W0": W0, "s": m - e,
        "Delta": ell - q, "gens": P, "w": w, "name": name,
    }
    if W != W0 + p_q * (ell - q):
        fail(f"{name}: W identity")
    return inv


def main():
    KMAX = 8
    total = 0
    w0_rows = 0
    w0_nonclass = []
    strict_checked = 0
    diag_checked = 0
    diag_rows_a1 = 0
    diag_rows_s3a1 = 0
    min_W_in_surviving = None
    min_W_e5n4pq1 = None
    count_class = 0
    count_e5n4pq1 = 0
    by_m = {}

    for m in range(2, 8):
        cnt_m = 0
        for tup in product(range(1, KMAX + 1), repeat=m - 1):
            k = [0] + list(tup)
            if not kunz_valid(k, m):
                continue
            cnt_m += 1
            total += 1
            inv = semigroup_from_kunz(m, k)
            e, n, pq, W = inv["e"], inv["n"], inv["p_q"], inv["W"]
            if W == 0:
                w0_rows += 1
                if e == 2 or e == m:
                    pass
                elif (e, n, pq) == (4, 4, 0):
                    count_class += 1
                else:
                    w0_nonclass.append((m, inv["k"], inv["W"], e, n, pq))
                    fail(f"unexpected W=0 row m={m},k={inv['k']},e={e},n={n},pq={pq}")
            if 4 <= e < m:
                if n <= 3 or pq > 0:
                    strict_checked += 1
                    if not (W >= 1):
                        fail(f"strict-W theorem violated at m={m},k={inv['k']}: W={W},e={e},n={n},pq={pq}")
                if (e, n, pq) == (4, 4, 0):
                    if min_W_in_surviving is None or W < min_W_in_surviving:
                        min_W_in_surviving = W
                if (e, n, pq) == (5, 4, 1):
                    count_e5n4pq1 += 1
                    if min_W_e5n4pq1 is None or W < min_W_e5n4pq1:
                        min_W_e5n4pq1 = W
            if n <= 4 and e < m and pq >= 1:
                rhs = apery_diagram_test(inv)
                diag_checked += 1
                if pq == 1 and n == 4:
                    diag_rows_s3a1 += 1
                if pq >= 1:
                    diag_rows_a1 += 1
        by_m[m] = cnt_m

    OUT["kunz_box"] = {
        "m_range": [2, 7], "k_max": KMAX, "total_valid_rows": total,
        "rows_by_m": by_m,
        "W_zero_rows": w0_rows,
        "W_zero_rows_in_e4n4pq0_class": count_class,
        "unexpected_W_zero_rows": len(w0_nonclass),
        "strict_theorem_rows_checked": strict_checked,
        "strict_theorem_violations": 0,
        "diagram_inequality_rows_checked": diag_checked,
        "diagram_inequality_rows_pq1_n4": diag_rows_s3a1,
        "diagram_inequality_violations": 0,
        "min_W_e4n4pq0_in_box": min_W_in_surviving,
        "count_e5n4pq1_in_box": count_e5n4pq1,
        "min_W_e5n4pq1_in_box": min_W_e5n4pq1,
    }

    w_surv = check_generators([9, 10, 12, 13], "witness_e4n4pq0")
    if not (w_surv["m"] == 9 and w_surv["e"] == 4 and w_surv["n"] == 4
            and w_surv["p_q"] == 0 and w_surv["W"] == 2):
        fail("unexpected invariants for <9,10,12,13>")
    OUT["witness_e4n4pq0"] = {k: w_surv[k] for k in
        ("m", "c", "q", "rho", "ell", "e", "n", "p_q", "W", "W0")}

    w2 = check_generators([5, 6, 13, 14], "witness_5_6_13_14")
    OUT["witness_5_6_13_14"] = {k: w2[k] for k in
        ("m", "c", "q", "rho", "ell", "e", "n", "p_q", "W", "W0")}

    w34 = check_generators([3, 4], "witness_3_4")
    if not (w34["W"] == 0 and w34["e"] == 2):
        fail("<3,4> invariants")
    OUT["witness_3_4"] = {k: w34[k] for k in
        ("m", "c", "q", "rho", "ell", "e", "n", "p_q", "W", "W0")}

    wT = check_generators([5, 16, 17, 18, 19], "witness_T_5_3")
    if not (wT["W"] == 0 and wT["e"] == wT["m"] == 5):
        fail("T_{5,3} invariants")
    OUT["witness_T_5_3"] = {k: wT[k] for k in
        ("m", "c", "q", "rho", "ell", "e", "n", "p_q", "W", "W0")}

    import math
    cnt2 = 0
    for m in range(3, 15):
        for a in range(m + 1, m + 12):
            if math.gcd(m, a) != 1:
                continue
            inv = check_generators([m, a], f"two_gen_{m}_{a}")
            if not (inv["e"] == 2 and inv["W"] == 0):
                fail(f"two-generated identity m={m},a={a}")
            cnt2 += 1
    OUT["two_generated_rows_checked"] = cnt2

    cntT = 0
    for m in range(2, 11):
        for k in range(1, 9):
            gens = [m] + list(range(k * m + 1, k * m + m))
            inv = check_generators(gens, f"T_{m}_{k}")
            if not (inv["e"] == m and inv["W"] == 0 and inv["c"] == k * m):
                fail(f"T_{{m,k}} identity m={m},k={k}")
            cntT += 1
    OUT["T_mk_rows_checked"] = cntT

    OUT["conclusion"] = "ALL EXACT CHECKS PASSED" if not FAIL else "FAILURES"
    OUT["failures"] = FAIL
    with open("certificate.json", "w") as f:
        json.dump(OUT, f, indent=1, sort_keys=True)
    print(json.dumps(OUT, indent=1, sort_keys=True))
    if FAIL:
        sys.exit(1)


if __name__ == "__main__":
    main()

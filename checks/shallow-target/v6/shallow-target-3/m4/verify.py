#!/usr/bin/env python3
"""Exact verifier for research/shallow-target-3/m4.

All arithmetic is exact integer arithmetic (and exact Fraction in the
algebraic identity checks); no floating point enters any assertion or
certificate field.
"""
import json
import sys
from fractions import Fraction

OUT = {}


def ceil_half(q):
    return (q + 1) // 2


def Q1(q):
    c = ceil_half(q)
    return 8 * (q - 1) * (2 * c * c - q + 1)


def decomposable_set(m, k):
    """k is a list k_1..k_{m-1}; return set of decomposable nonzero residues."""
    w = [0] + [r + m * k[r - 1] for r in range(1, m)]
    vals = w[1:]
    sums = set()
    for i in range(len(vals)):
        wi = vals[i]
        for j in range(i, len(vals)):
            sums.add(wi + vals[j])
    return {r for r in range(1, m) if w[r] in sums}


def invariants_from_k(m, k):
    """Exact invariants of a valid Kunz vector."""
    w = [0] + [r + m * k[r - 1] for r in range(1, m)]
    q = max(k)
    rmax = max(r for r in range(1, m) if k[r - 1] == q)
    rho = m - 1 - rmax
    c = q * m - rho
    D = sum(q - x for x in k)
    dec = decomposable_set(m, k)
    s = len(dec)
    e = m - s
    # conductor c and L = S cap [0,c): |L| = c - genus; use identity Delta = D - rho = ell - q.
    ell = q + D - rho
    W = e * ell - c
    slack = e * D - s * q
    return {
        "m": m, "k": k, "q": q, "rho": rho, "c": c, "D": D,
        "e": e, "s": s, "ell": ell, "W": W, "slack": slack,
        "dec": sorted(dec),
    }


def valid_kunz_box(mmax, qmax):
    """Yield all (m,k) with 2<=m<=mmax, 1<=k_r<=qmax and valid Kunz inequalities."""
    rows = []
    for m in range(2, mmax + 1):
        kk = [0] * m  # 1-indexed

        def leaf():
            k = kk[1:m]
            inv = invariants_from_k(m, k)
            rows.append(inv)

        def dfs(r):
            if r == m:
                leaf()
                return
            for v in range(1, qmax + 1):
                ok = True
                # inequalities with i+r >= m (assigned target i+r-m < r)
                for i in range(1, r):
                    if i + r >= m and kk[i] + v + 1 < kk[i + r - m]:
                        ok = False
                        break
                if ok and 2 * r >= m and 1 <= 2 * r - m < r:
                    if 2 * v + 1 < kk[2 * r - m]:
                        ok = False
                if ok:
                    for i in range(1, r):
                        j = r - i
                        if 1 <= j < r and j >= i:
                            if kk[i] + kk[j] < v:
                                ok = False
                                break
                if ok:
                    kk[r] = v
                    dfs(r + 1)
            kk[r] = 0

        dfs(1)
    return rows


def check_kunz_box():
    raw = valid_kunz_box(8, 5) + valid_kunz_box(9, 4)
    # dedupe overlaps (m<=8, q<=4) exactly
    seen = {}
    for inv in raw:
        seen[(inv["m"], tuple(inv["k"]))] = inv
    rows = [seen[key] for key in sorted(seen)]
    n = len(rows)
    pb_ok = 0
    quad_cov = 0
    quad_bad = 0
    boundary_rows = 0
    boundary_bad = 0
    identity_ok = 0
    c1_viol = 0
    for inv in rows:
        q, D, s, e, m = inv["q"], inv["D"], inv["s"], inv["e"], inv["m"]
        slack = inv["slack"]
        # PB integer form: Q1(q)*s <= (2c D + q - 1)^2, q>=2? theorem q>=3
        if q >= 3:
            c = ceil_half(q)
            assert Q1(q) * s <= (2 * c * D + q - 1) ** 2
            pb_ok += 1
            # new condition -> C1
            if Q1(q) * e * e * s > (2 * c * q * s + e * (q - 1) - 2 * c) ** 2:
                quad_cov += 1
                if slack < 0:
                    quad_bad += 1
        # boundary theorem check
        if q >= 4 and s >= 2 and D == q + 1:
            boundary_rows += 1
            if e < s:
                boundary_bad += 1
        # identity eD - sq = W + (e-1)rho
        if slack == inv["W"] + (e - 1) * inv["rho"]:
            identity_ok += 1
        if slack < 0:
            c1_viol += 1
    OUT["box"] = {
        "description": "all valid Kunz vectors: 2<=m<=8, 1<=k_r<=5 plus 2<=m<=9, 1<=k_r<=4",
        "rows": n,
        "pair_bound_checked_q_ge_3": pb_ok,
        "new_quadratic_condition_holds": quad_cov,
        "new_quadratic_condition_violations": quad_bad,
        "boundary_D_eq_q_plus_1_rows": boundary_rows,
        "boundary_D_eq_q_plus_1_e_lt_s": boundary_bad,
        "identity_checked": identity_ok,
        "c1_violations_in_box": c1_viol,
    }
    assert quad_bad == 0 and boundary_bad == 0 and c1_viol == 0 and identity_ok == n
    return OUT["box"]


def gen_compositions(total, n):
    if n == 1:
        yield (total,)
        return
    for x in range(total + 1):
        for rest in gen_compositions(total - x, n - 1):
            yield (x,) + rest


def enumerate_D_layer(m, q, D):
    """All valid normalized Kunz vectors with max k=q and sum(q-k)=D."""
    found = []
    for rho in range(0, min(m - 1, D) + 1):
        rstar = m - 1 - rho
        b = [None] + [q if r <= rstar else q - 1 for r in range(1, m)]
        if any(b[r] < 1 for r in range(1, m)):
            continue
        Delta = D - rho
        if Delta < 0:
            continue
        # caps d_r <= b_r-1
        caps = [0] + [b[r] - 1 for r in range(1, m)]
        suf = [0] * (m + 2)
        for r in range(m - 1, 0, -1):
            suf[r] = suf[r + 1] + caps[r]

        def rec(r, left, cur):
            if r == m:
                if left == 0:
                    k = [None] * (m - 1)
                    for rr in range(1, m):
                        k[rr - 1] = b[rr] - cur[rr - 1]
                    if k[rstar - 1] != q:
                        return
                    # full Kunz check
                    w = [0] + [rr + m * k[rr - 1] for rr in range(1, m)]
                    ok = True
                    for x in range(1, m):
                        for y in range(x, m):
                            t = x + y
                            if t < m:
                                if w[t] > w[x] + w[y]:
                                    ok = False
                                    break
                            else:
                                if w[t - m] > w[x] + w[y]:
                                    ok = False
                                    break
                        if not ok:
                            break
                    if ok:
                        found.append(invariants_from_k(m, k))
                return
            if r == rstar:
                if left <= suf[r]:
                    cur.append(0)
                    rec(r + 1, left, cur)
                    cur.pop()
                return
            remcap = suf[r + 1]
            lo = max(0, left - remcap)
            hi = min(caps[r], left)
            for v in range(lo, hi + 1):
                cur.append(v)
                rec(r + 1, left - v, cur)
                cur.pop()

        rec(1, Delta, [])
    return found


def check_boundary_layers():
    specs = [(4, 14), (5, 12), (6, 11), (7, 10), (8, 9)]
    summary = []
    for q, mmax in specs:
        total = 0
        bad = 0
        for m in range(3, mmax + 1):
            rows = enumerate_D_layer(m, q, q + 1)
            for inv in rows:
                if inv["s"] >= 2:
                    total += 1
                    if inv["e"] < inv["s"]:
                        bad += 1
        assert bad == 0
        summary.append({"q": q, "m_max": mmax, "D_q": q + 1, "rows_s_ge_2": total,
                        "violations_e_lt_s": bad})
    # D=q layer cited from m6; check it too in same ranges
    total0 = 0
    bad0 = 0
    for q, mmax in specs:
        for m in range(3, mmax + 1):
            for inv in enumerate_D_layer(m, q, q):
                if inv["s"] >= 2:
                    total0 += 1
                    if inv["e"] < inv["s"]:
                        bad0 += 1
    assert bad0 == 0
    # B2 finite ingredients: pair bound floors and the unique open q=4 case.
    floors = {}
    for q, D in [(4, 6), (5, 7), (6, 8)]:
        c = ceil_half(q)
        num = (2 * c * D + q - 1) ** 2
        den = Q1(q)
        floors[str(q)] = {"D_q": D, "floor_pair_bound": num // den,
                          "pair_bound_exact_num": num, "pair_bound_exact_den": den}
    assert floors["4"]["floor_pair_bound"] == 6
    assert floors["5"]["floor_pair_bound"] == 4
    assert floors["6"]["floor_pair_bound"] == 5
    rows11 = enumerate_D_layer(11, 4, 6)
    max_s = max(inv["s"] for inv in rows11)
    bad11 = sum(1 for inv in rows11 if inv["s"] >= 2 and inv["e"] >= 5 and inv["e"] < inv["s"])
    assert max_s == 5 and bad11 == 0
    OUT["boundary_D_q_plus_1"] = {"layers": summary, "D_q_q_rows_s_ge_2": total0,
                                  "D_q_q_violations": bad0}
    OUT["boundary_D_q_plus_2"] = {
        "pair_bound_floors": floors,
        "q4_D6_m11_rows": len(rows11),
        "q4_D6_m11_max_s": max_s,
        "q4_D6_m11_e_ge_5_e_lt_s": bad11,
    }
    return OUT["boundary_D_q_plus_1"]


def check_algebra_identity():
    # Verify the completing-square rational identity of the pair bound for q=3..60.
    checked = 0
    for q in range(3, 61):
        c = ceil_half(q)
        A = Fraction(1, q - 1) - Fraction(1, 2 * c * c)
        B = Fraction(1, q - 1)  # coefficient of D
        # f(X) = B*D*X + (1/(2c)) X - A X^2 <= (B D + 1/(2c))^2/(4A)
        # = (2cD + q - 1)^2 / (8(q-1)(2c^2 - q + 1))
        # check identity of denominator constant:
        assert 4 * A == Fraction(2 * (2 * c * c - q + 1), c * c * (q - 1))
        # and for sample integer D values exact inequality equals algebra
        for D in [0, 1, 2, q, q + 1, 2 * q + 3, 37]:
            lhs = (2 * c * D + q - 1) ** 2
            rhs = 8 * (q - 1) * (2 * c * c - q + 1)
            # f at the real vertex represented by exact rational max = lhs/rhs
            maxv = Fraction(lhs, rhs)
            # compare a few integer X values directly with exact expression
            for X in [0, 1, D // 2, D]:
                Y = D - X
                val = Fraction(X * X, 2 * c * c) + Fraction(X, 2 * c) + Fraction(X * Y, q - 1)
                assert val <= maxv
            checked += 1
    OUT["algebra"] = {"q_range": [3, 60], "rational_checks": checked,
                      "pair_bound_formula": "s <= (2*c*D_q + q - 1)^2 / (8*(q-1)*(2*c^2 - q + 1)), c=ceil(q/2)"}
    return OUT["algebra"]


def check_novel_witness():
    # Exact witness in the new range, outside prior filters.
    m = 70
    gens = [70, 78, 87, 95, 101, 105, 124, 136, 168, 170, 181, 186, 191, 195, 197]
    # Dijkstra Apéry (exact integers)
    import heapq
    INF = 10 ** 18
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
    assert all(x < INF for x in dist)
    maxA = max(dist)
    c = maxA - m + 1
    q = (c + m - 1) // m
    rho = q * m - c
    k = [(dist[r] - r) // m for r in range(1, m)]
    assert all((dist[r] - r) % m == 0 for r in range(1, m))
    # prove k is a valid Kunz vector
    w = [0] + [r + m * k[r - 1] for r in range(1, m)]
    assert w == dist
    for r in range(1, m):
        for s in range(r, m):
            t = r + s
            assert (w[t] if t < m else w[t - m]) <= w[r] + w[s]
    inv = invariants_from_k(m, k)
    assert inv["q"] == 4 and inv["rho"] == 25 and inv["c"] == 255
    assert inv["e"] == 15 and inv["s"] == 55 and inv["D"] == 83
    assert inv["ell"] == 62 and inv["W"] == 675 and inv["slack"] == 1025
    # verify minimal generators directly equal gens
    inS = set()
    for r in range(m):
        x = dist[r]
        while x <= c + m:
            inS.add(x)
            x += m
    mins = []
    for x in range(1, c + m + 1):
        if x in inS and not any((a in inS and x - a in inS) for a in range(1, x)):
            mins.append(x)
    assert mins == gens
    q0 = q
    c0 = ceil_half(q0)
    cond_lhs = Q1(q0) * inv["e"] ** 2 * inv["s"]
    cond_rhs = (2 * c0 * q0 * inv["s"] + inv["e"] * (q0 - 1) - 2 * c0) ** 2
    assert cond_lhs > cond_rhs
    # prior filters fail:
    assert inv["e"] ** 2 < inv["s"] * (2 * q0 + 3)          # old m5 quadratic
    assert 4 * inv["e"] < m                                  # DELF e >= m/4
    assert 2 * (inv["e"] - 1) * inv["rho"] < (inv["e"] - 2) * (m - 1)  # Zhai
    assert q0 * (inv["s"] - inv["e"]) > 2 * inv["e"]        # boundary band
    assert m > 19 and c > 200 and (c - inv["ell"]) > 100    # small boxes / genus
    # 3e < m
    assert 3 * inv["e"] < m
    OUT["novel_witness"] = {
        "m": m, "generators": gens, "q": q0, "rho": rho, "c": c,
        "k": k, "e": inv["e"], "s": inv["s"], "D_q": inv["D"],
        "ell": inv["ell"], "W": inv["W"], "C1_slack": inv["slack"],
        "new_condition_lhs": cond_lhs, "new_condition_rhs": cond_rhs,
        "old_quadratic_holds": False, "DELF_holds": False, "Zhai_holds": False,
        "boundary_band_holds": False,
    }
    return OUT["novel_witness"]


def main():
    check_kunz_box()
    check_boundary_layers()
    check_algebra_identity()
    check_novel_witness()
    import os
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "certificate.json"), "w") as f:
        json.dump(OUT, f, indent=2, sort_keys=True)
    print("VERIFY OK")
    print(json.dumps(OUT, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

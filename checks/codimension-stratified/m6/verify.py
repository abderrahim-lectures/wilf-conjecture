#!/usr/bin/env python3
"""Exact verifier for the n<=2 equality/defect classification and the sharp n=2 W-bound.

All assertions use Python int arithmetic only; no floating point is used.
Run from this directory: python3 verify.py
"""
import json
import math
import time
from collections import Counter

# ----------------------------------------------------------------------------
# Exact Kunz enumeration (independent implementation)
# ----------------------------------------------------------------------------
def gen_kunz(m, qmax):
    """Yield all Kunz vectors (0,k_1,...,k_{m-1}) with 1 <= k_i <= qmax."""
    if m < 2:
        return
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
            # Kunz inequalities k_a + k_b + eps >= k_{a+b mod m} for a+b <= i
            for a in range(1, i // 2 + 1):
                b = i - a
                eps = 1 if a + b >= m else 0
                if k[a] + k[b] + eps < v:
                    ok = False
                    break
            if ok:
                # inequalities involving a new index i as the first summand and
                # an already assigned index b (targets already assigned, since
                # (i+b) mod m < i when i+b >= m, and i+b > i is unassigned)
                for b in range(1, i + 1):
                    s = i + b
                    if s >= m:
                        eps = 1
                        target = s - m
                        # target < i unless s == m + i? impossible for b<=i<m
                        if k[b] + v + eps < k[target]:
                            ok = False
                            break
            if ok:
                yield from rec(i + 1)
        k[i] = 0

    yield from rec(1)


def analyse_kunz(k):
    """Return exact invariants from a Kunz vector; returns None for depth 1.

    Invariants follow the definitions of results/proof-patterns.md 2.1:
    X = Ap(S,m), c = max X - m + 1, q = ceil(c/m), rho = qm-c.
    """
    m = len(k)
    if m < 2 or k[0] != 0:
        raise ValueError("bad Kunz vector")
    X = [i + m * k[i] for i in range(m)]
    maxX = max(X)
    c = maxX - m + 1
    q = (c + m - 1) // m
    # consistency with max(k)
    if q != max(k):
        raise AssertionError(("depth mismatch", k, q, max(k)))
    rho = q * m - c
    assert 0 <= rho < m
    Xset = set(X)
    Xnz = [x for x in X if x > 0]
    # x in X\{0} is decomposable iff x = y+z with y,z in X\{0}
    dec = set()
    for y in Xnz:
        for z in Xnz:
            s = y + z
            if s in Xset:
                dec.add(s)
    prim_ap = sorted(x for x in Xnz if x not in dec)
    P = sorted([m] + prim_ap)
    e = len(P)
    n = sum(1 for p in P if p < c)
    pq = sum(1 for p in P if c <= p < c + m)
    assert e == n + pq
    D = m - e
    assert D == len(dec)
    # |L| by counting Apéry contributions: |L| = sum_x max(0, q-level(x))
    # level(x) = floor((x+rho)/m)
    Lsize = sum(max(0, q - ((x + rho) // m)) for x in X)
    tau = Lsize - q
    W = e * Lsize - c
    assert W == e * tau - q * D + rho
    return dict(m=m, c=c, q=q, rho=rho, X=X, P=P, e=e, n=n, pq=pq,
                D=D, Lsize=Lsize, tau=tau, W=W, dec=len(dec))


# ----------------------------------------------------------------------------
# Independent brute-force check for an explicit generating set
# ----------------------------------------------------------------------------
def semigroup_invariants_from_gens(gens, bound=None):
    """Exact invariants computed by explicit closure (no Kunz coordinates)."""
    gens = sorted(set(gens))
    m = gens[0]
    if bound is None:
        bound = 4 * max(gens) + 10
    # closure up to bound (conductor is well below for our small families)
    S = {0}
    frontier = {0}
    while frontier:
        nf = set()
        for x in frontier:
            for g in gens:
                y = x + g
                if y <= bound and y not in S:
                    S.add(y)
                    nf.add(y)
        frontier = nf
    # determine conductor
    # find first c such that all >=c up to bound are in S and c-1 not in S
    c = 1
    while True:
        if c not in S:
            c += 1
            continue
        # check no gap >= c within bound
        if all(y in S for y in range(c, bound + 1)):
            break
        c += 1
    # Apéry wrt m
    X = []
    for r in range(m):
        x = r
        while x not in S:
            x += m
        X.append(x)
    Xset = set(X)
    Xnz = [x for x in X if x > 0]
    dec = set()
    for y in Xnz:
        for z in Xnz:
            s = y + z
            if s in Xset:
                dec.add(s)
    prim_ap = sorted(x for x in Xnz if x not in dec)
    P = sorted([m] + prim_ap)
    L = [x for x in range(c) if x in S]
    e = len(P)
    n = sum(1 for p in P if p < c)
    pq = sum(1 for p in P if c <= p < c + m)
    D = m - e
    q = (c + m - 1) // m
    rho = q * m - c
    W = e * len(L) - c
    assert W == e * (len(L) - q) - q * D + rho
    return dict(m=m, c=c, q=q, rho=rho, P=P, e=e, n=n, pq=pq,
                D=D, Lsize=len(L), tau=len(L) - q, W=W)


def T_gens(m, q):
    # T_{m,q} = {0,m,...,(q-1)m} U [qm,infty), minimal generators
    assert q >= 1 and m >= 2
    return [m] + list(range(q * m + 1, (q + 1) * m))


def Tprime_gens(m, q):
    # T'_{m,q} = {0,m,...,(q-1)m} U [qm-1,infty), valid for m>=3,q>=2
    assert q >= 2 and m >= 3
    return [m, q * m - 1] + list(range(q * m + 1, q * m + m - 1))


def main():
    t0 = time.time()
    cert = {
        "description": "Exact certificate: n<=2 equality/defect classification and sharp n=2 W-bound",
        "arithmetic": "Python int only (no floats)",
        "checks": {},
    }
    failures = []

    def check(name, cond, detail=""):
        cert["checks"][name] = {"pass": bool(cond), "detail": detail}
        if not cond:
            failures.append((name, detail))

    # ------------------------------------------------------------------
    # 1. Sharp n=2 bound and classifications on exhaustive Kunz boxes
    # ------------------------------------------------------------------
    boxes = [(8, 7), (9, 6)]
    box_stats = {}
    for (M, Q) in boxes:
        t1 = time.time()
        total = 0
        depth1 = 0
        bound_cases = 0
        bound_eq = 0
        bound_min_slack = None
        w0_nle2 = 0
        w1_nle2 = 0
        w1_q2 = 0
        w0_all = 0
        w1_all = 0
        unexpected = []
        eq_examples = []
        for m in range(2, M + 1):
            for k in gen_kunz(m, Q):
                inv = analyse_kunz(k)
                if inv is None or inv["q"] == 1:
                    depth1 += 1
                    continue
                total += 1
                W, n, D, q, e = inv["W"], inv["n"], inv["D"], inv["q"], inv["e"]
                is_T = (D == 0 and inv["tau"] == 0 and inv["rho"] == 0)
                is_Tp = (D == 0 and inv["tau"] == 0 and inv["rho"] == 1)
                is_spor = (inv["P"] == [4, 5, 11] or inv["P"] == [4, 7, 13])
                if W == 0:
                    w0_all += 1
                if W == 1:
                    w1_all += 1
                if n <= 2:
                    # W=0 classification for n<=2
                    if W == 0:
                        w0_nle2 += 1
                        if not (e == 2 or is_T):
                            unexpected.append(("W0_nle2", m, k, inv))
                    if W == 1:
                        w1_nle2 += 1
                        if not (is_Tp or is_spor):
                            unexpected.append(("W1_nle2", m, k, inv))
                    # converses
                    if (e == 2 or is_T) and W != 0:
                        unexpected.append(("conv_W0", m, k, inv))
                    if (is_Tp or is_spor) and W != 1:
                        unexpected.append(("conv_W1", m, k, inv))
                if q == 2 and W == 1:
                    w1_q2 += 1
                    if not (is_Tp or inv["P"] == [4, 5, 11]):
                        unexpected.append(("W1_q2", m, k, inv))
                # D=0 classification (all n)
                if D == 0:
                    if (W == 0) != (inv["tau"] == 0 and inv["rho"] == 0):
                        unexpected.append(("D0_W0", m, k, inv))
                    if (W == 1) != (inv["tau"] == 0 and inv["rho"] == 1):
                        unexpected.append(("D0_W1", m, k, inv))
                # sharp n=2 bound
                if n == 2 and D >= 1:
                    R = D + 1
                    g = math.gcd(q, R)
                    assert (q * (R - 1) - R + g) % 2 == 0
                    tmin = (q * (R - 1) - R + g) // 2
                    rhs = inv["pq"] * tmin + inv["rho"] - R + g
                    slack = W - rhs
                    if slack < 0:
                        unexpected.append(("bound", m, k, inv, rhs))
                    bound_cases += 1
                    if slack == 0:
                        bound_eq += 1
                        if len(eq_examples) < 8:
                            eq_examples.append({"m": m, "q": q, "D": D,
                                                "pq": inv["pq"], "rho": inv["rho"],
                                                "W": W, "P": inv["P"]})
                    if bound_min_slack is None or slack < bound_min_slack:
                        bound_min_slack = slack
                    # e>=3 => W>=1
                    if e >= 3 and W < 1:
                        unexpected.append(("e>=3_W<1", m, k, inv))
                    if e == 2 and W != 0:
                        unexpected.append(("e=2_W!=0", m, k, inv))
        stats = {
            "m_max": M, "q_max": Q, "semigroups_depth_ge2": total,
            "depth1_skipped": depth1,
            "bound_cases_n2_Dge1": bound_cases,
            "bound_equalities": bound_eq,
            "bound_min_slack": bound_min_slack,
            "W0_all": w0_all, "W1_all": w1_all,
            "W0_n_le_2": w0_nle2, "W1_n_le_2": w1_nle2, "W1_q_eq_2": w1_q2,
            "unexpected": len(unexpected),
            "seconds": round(time.time() - t1, 2),
            "bound_equality_examples": eq_examples,
        }
        box_stats[f"m<={M},q<={Q}"] = stats
        check(f"box_m{M}_q{Q}_no_unexpected", len(unexpected) == 0,
              "" if not unexpected else str(unexpected[:3]))
    cert["box_stats"] = box_stats

    # ------------------------------------------------------------------
    # 2. Exact invariants of T_{m,q}, T'_{m,q}, and the two sporadics
    # ------------------------------------------------------------------
    fam = {"T": 0, "Tprime": 0}
    for m in range(2, 13):
        for q in range(1, 13):
            inv = semigroup_invariants_from_gens(T_gens(m, q), bound=(q + 4) * m + 10)
            ok = (inv["c"] == q * m and inv["q"] == q and inv["rho"] == 0
                  and inv["D"] == 0 and inv["tau"] == 0 and inv["W"] == 0
                  and inv["n"] == (0 if q == 1 else 1) and inv["e"] == m)
            check(f"T_{m}_{q}", ok, str(inv) if not ok else "")
            fam["T"] += 1
    for m in range(3, 13):
        for q in range(2, 13):
            inv = semigroup_invariants_from_gens(Tprime_gens(m, q), bound=(q + 4) * m + 10)
            ok = (inv["c"] == q * m - 1 and inv["q"] == q and inv["rho"] == 1
                  and inv["D"] == 0 and inv["tau"] == 0 and inv["W"] == 1
                  and inv["n"] == 1 and inv["e"] == m)
            check(f"Tp_{m}_{q}", ok, str(inv) if not ok else "")
            fam["Tprime"] += 1
    sp = {}
    for gens in ([4, 5, 11], [4, 7, 13]):
        inv = semigroup_invariants_from_gens(gens, bound=80)
        key = "<" + ",".join(map(str, gens)) + ">"
        sp[key] = inv
        ok = (inv["P"] == gens and inv["W"] == 1 and inv["n"] == 2
              and inv["D"] == 1 and inv["e"] == 3)
        check("sporadic_" + key, ok, str(inv) if not ok else "")
    cert["families_checked"] = fam
    cert["sporadics"] = sp
    # explicit values required by the proof
    check("sporadic_4_5_11",
          sp["<4,5,11>"]["m"] == 4 and sp["<4,5,11>"]["c"] == 8
          and sp["<4,5,11>"]["q"] == 2 and sp["<4,5,11>"]["rho"] == 0
          and sp["<4,5,11>"]["pq"] == 1 and sp["<4,5,11>"]["Lsize"] == 3)
    check("sporadic_4_7_13",
          sp["<4,7,13>"]["m"] == 4 and sp["<4,7,13>"]["c"] == 11
          and sp["<4,7,13>"]["q"] == 3 and sp["<4,7,13>"]["rho"] == 1
          and sp["<4,7,13>"]["pq"] == 1 and sp["<4,7,13>"]["Lsize"] == 4)

    # ------------------------------------------------------------------
    # 3. Ceiling-sum identity and tau_min integrality
    # ------------------------------------------------------------------
    ident_cases = 0
    for R in range(1, 60):
        for q in range(R, 120):
            g = math.gcd(q, R)
            lhs = sum(-((-r * q) // R) for r in range(1, R + 1))  # sum ceil(rq/R)
            rhs = (q * (R + 1) + R - g) // 2
            if lhs != rhs:
                failures.append(("ceil_identity", (R, q, lhs, rhs)))
            num = q * (R - 1) - R + g
            if num % 2 != 0:
                failures.append(("tau_min_integrality", (R, q)))
            ident_cases += 1
    check("ceiling_identity_cases", ident_cases == sum(120 - R for R in range(1, 60)), str(ident_cases))

    # ------------------------------------------------------------------
    # 4. Exhaustive check of the candidate list for W=1 in the n=2 proof
    # ------------------------------------------------------------------
    # Find all (R,q,pq,rho) with R>=2, q>=R, pq>=1, 0<=rho<R+1 (m=e+D)
    # whose bound  p_q*tmin + rho - R + g  is <= 1.
    candidates = []
    for R in range(2, 30):
        for q in range(R, 80):
            g = math.gcd(q, R)
            tmin = (q * (R - 1) - R + g) // 2
            for pq in range(1, 10):
                for rho in range(0, R + 2):  # rho < m = (2+pq)+(R-1) <= R+1+pq
                    b = pq * tmin + rho - R + g
                    if b <= 1:
                        candidates.append((R, q, pq, rho, b))
    # expected list: (R,q,pq,rho,b)
    expected = {
        (2, 2, 1, 0, 1),
        (2, 3, 1, 0, 0),
        (2, 3, 1, 1, 1),
        (2, 3, 2, 0, 1),
        (2, 5, 1, 0, 1),
        (3, 4, 1, 0, 1),
    }
    # restrict to the actual m = 2+pq+R-1 = R+pq+1 condition rho < m
    cand_set = {c for c in candidates if c[3] < c[0] + c[2] + 1}
    check("W1_candidate_list", cand_set == expected,
          f"got {sorted(cand_set)}")
    cert["W1_candidates"] = sorted(cand_set)

    # Check the level-incompatibility intervals for the 4 non-realised candidates
    # (R,q,pq,rho): (2,3,1,0),(2,3,2,0),(2,5,1,0),(3,4,1,0)
    # For each, tau=tau_min forces j_r = ceil(r q / R); we check that no integer u
    # satisfies floor((r u + rho)/m) = j_r for every r, with m = R+pq+1.
    def exists_u(R, q, pq, rho):
        m = R + pq + 1
        js = [-((-r * q) // R) for r in range(1, R + 1)]
        # search u in [m+1, q*m] (finite interval, exact)
        for u in range(m + 1, q * m + 1):
            if all((r * u + rho) // m == js[r - 1] for r in range(1, R + 1)):
                return u
        return None
    # for the two realised cases the forced u should exist and equal 5, 7
    u245 = exists_u(2, 2, 1, 0)
    u347 = exists_u(2, 3, 1, 1)
    check("forced_u_realised", u245 == 5 and u347 == 7, f"{u245},{u347}")
    nonexist = {}
    for tup in [(2, 3, 1, 0), (2, 3, 2, 0), (2, 5, 1, 0), (3, 4, 1, 0)]:
        u = exists_u(*tup)
        nonexist[str(tup)] = u
        check("nonrealised_" + str(tup), u is None, f"u={u}")
    cert["forced_u"] = {"realised_2_2_1_0": u245, "realised_2_3_1_1": u347,
                        "nonrealised": nonexist}

    # ------------------------------------------------------------------
    # 5. Sidon max-element lemma finite check (used in q=2, W=1)
    # ------------------------------------------------------------------
    # Check: for all B_2 sets C of size n in [0,L] with all pair sums distinct,
    # max(C) >= n(n-1)/2, for n<=6 and small L (exact exhaustive).
    sidon_ok = True
    sidon_cases = 0
    for n in range(2, 6):
        # enumerate subsets of [0,L] containing 0 with size n
        L = n * n + 2
        import itertools
        for rest in itertools.combinations(range(1, L + 1), n - 1):
            C = (0,) + rest
            sums = [C[i] + C[j] for i in range(n) for j in range(i, n)]
            if len(set(sums)) == n * (n + 1) // 2:
                sidon_cases += 1
                if C[-1] < n * (n - 1) // 2:
                    sidon_ok = False
    check("sidon_max_element", sidon_ok, f"cases={sidon_cases}")
    cert["sidon_cases"] = sidon_cases

    # ------------------------------------------------------------------
    cert["failures"] = failures
    cert["pass"] = (len(failures) == 0)
    cert["elapsed_seconds"] = round(time.time() - t0, 2)
    with open("certificate.json", "w") as f:
        json.dump(cert, f, indent=2, sort_keys=True)
    print("checks:", len(cert["checks"]), "failures:", len(failures))
    print("box stats:", json.dumps(box_stats, indent=2))
    print("W=1 candidates:", sorted(cand_set))
    print("sporadics:", json.dumps(sp, indent=2, sort_keys=True))
    print("elapsed:", round(time.time() - t0, 2), "s")
    if failures:
        print("FAILURES:", failures[:10])
        raise SystemExit(1)
    print("ALL EXACT CHECKS PASSED")


if __name__ == "__main__":
    main()

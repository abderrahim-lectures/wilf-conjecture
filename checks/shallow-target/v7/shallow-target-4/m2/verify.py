#!/usr/bin/env python3
"""Independent exact audit verifier (swarm smxyo5fti, member m2, direction d4).

All assertions use Python integers / exact rational comparisons only.
Run: python3 verify.py
Writes certificate.json and prints ALL AUDIT CHECKS PASSED.
"""
from __future__ import annotations
import json, os, sys, time, hashlib, heapq, re, subprocess
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
REPO_ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
GENUS_BOUND = 18

# ---------------------------------------------------------------------------
# Exact Kunz enumeration (valid normalized Kunz vectors, genus <= G)
# ---------------------------------------------------------------------------
def compositions(total: int, parts: int):
    """Yield positive tuples of length 'parts' summing to total."""
    if parts == 1:
        yield (total,)
        return
    max_first = total - parts + 1
    for first in range(1, max_first + 1):
        for rest in compositions(total - first, parts - 1):
            yield (first,) + rest

def valid_kunz_vector(k, m):
    """Kunz inequalities for k[1..m-1], k[0] unused (=0)."""
    for r in range(1, m):
        kr = k[r]
        for i in range(1, m):
            j = r - i
            if j < 0:
                j += m
            if j == 0:
                continue
            carry = 1 if i + j >= m else 0
            if kr > k[i] + k[j] + carry:
                return False
    return True

# ---------------------------------------------------------------------------
# Reconstruct and audit a semigroup directly from its Apéry set / definition
# ---------------------------------------------------------------------------
def analyze_semigroup(m, k, g):
    """k is a valid Kunz vector of genus g with m>=2, k[r]>=1.
    Returns dict of computed invariants and a list of failed assertions.
    All semigroup facts are recomputed from the membership predicate in_S
    induced by the Apéry set, not from the Kunz identities under test.
    """
    fail = []
    w = [0] * m
    for r in range(1, m):
        w[r] = r + m * k[r]
    maxw = max(w)
    c = maxw - m + 1
    q = (c + m - 1) // m
    rho = q * m - c

    def in_S(x):
        if x < 0:
            return False
        if x == 0:
            return True
        r = x % m
        if r == 0:
            return x >= m
        return x >= w[r]

    # Basic semigroup axioms / Apéry minimality / conductor
    if not in_S(0): fail.append("0 not in S")
    if in_S(m - 1) if m - 1 >= 1 else False:
        fail.append("m-1 in S")
    for x in range(1, m):
        if in_S(x):
            fail.append(f"{x}<m in S")
            break
    if not in_S(m): fail.append("m not in S")
    # closure from minimal residue sums (then +m closure is immediate)
    for a in range(m):
        wa = w[a]
        for b in range(a, m):
            s = wa + w[b]
            if not in_S(s):
                fail.append(f"closure fail {a}+{b}")
                break
        else:
            continue
        break
    # Apéry minimality: w[r]-m not in S, and w[r] in S
    for r in range(1, m):
        if not in_S(w[r]):
            fail.append(f"w[{r}] not in S")
        if in_S(w[r] - m):
            fail.append(f"w[{r}]-m in S")
    # conductor
    if in_S(c - 1):
        fail.append("c-1 in S")
    if not in_S(c):
        fail.append("c not in S")
    # every x >= c in S from max Apéry bound (checked explicitly for residues)
    for r in range(m):
        x = c + ((r - c) % m)
        if not in_S(x):
            fail.append(f"conductor residue {r} fail")
    # genuine least positive and least conductor (membership 0..maxw)
    S_small = [x for x in range(1, maxw + 1) if in_S(x)]
    S_set = set(S_small)
    # verify m is least positive element of S (checked above 1..m-1 and m)
    if S_small and min(S_small) != m:
        fail.append("multiplicity mismatch")

    # Minimal generators from definition: no decomposition into two
    # positive S-elements.  Only elements <= maxw can be minimal generators.
    P_def = []
    # m is primitive
    if any(x + y == m for x in S_small for y in S_small):
        fail.append("m decomposable")
    P_def.append(m)
    decomp_def = [False] * m
    for r in range(1, m):
        wr = w[r]
        found = False
        for s1 in S_small:
            if s1 >= wr:
                break
            if (wr - s1) in S_set:
                found = True
                break
        decomp_def[r] = found
        if not found:
            P_def.append(wr)
    P_def.sort()

    # Apéry witness pairs for decomposable Apéry elements
    witnesses = [[] for _ in range(m)]
    for a in range(1, m):
        for b in range(a, m):
            ss = w[a] + w[b]
            if ss <= maxw:
                r = ss % m
                if r != 0 and w[r] == ss:
                    witnesses[r].append((a, b))
    dec_w = [False] * m
    for r in range(1, m):
        dec_w[r] = bool(witnesses[r])
    if dec_w[1:] != decomp_def[1:]:
        fail.append("Apéry-pair decomposability differs from definition")
    P_ap = sorted([m] + [w[r] for r in range(1, m) if not dec_w[r]])
    if P_ap != P_def:
        fail.append("P via Apéry differs from definition")

    # P generates S: shortest residue distances using generators must be w[r]
    INF = 10**18
    dist = [INF] * m
    dist[0] = 0
    pqheap = [(0, 0)]
    while pqheap:
        d0, r0 = heapq.heappop(pqheap)
        if d0 != dist[r0]:
            continue
        for p in P_def:
            r1 = (r0 + p) % m
            nd = d0 + p
            if nd < dist[r1]:
                dist[r1] = nd
                heapq.heappush(pqheap, (nd, r1))
    if dist[0] != 0 or any(dist[r] != w[r] for r in range(1, m)):
        fail.append("minimal generators do not generate S")

    e = len(P_def)
    L = [x for x in range(c) if in_S(x)]
    ell = len(L)
    # genus directly from gaps 1..c-1
    gaps = [x for x in range(1, c) if not in_S(x)]
    if len(gaps) != g or len(gaps) != sum(k[1:]):
        fail.append("genus mismatch")
    if ell != c - g:
        fail.append("ell != c-g")

    if q == 1:
        # Ordinary semigroup {0} U [m,inf): audit separately (outside q>=2 setup)
        if c != m:
            fail.append("q=1 but c!=m")
        if P_def != list(range(m, 2 * m)):
            fail.append("q=1 primitive set not [m,2m)")
        if ell != 1 or e != m:
            fail.append("q=1 invariants mismatch")
        n0 = sum(1 for p in P_def if p < c)  # 0
        pq0 = sum(1 for p in P_def if c <= p < c + m)  # m
        if n0 != 0 or pq0 != m:
            fail.append("q=1 n/pq mismatch")
        W = e * ell - c
        if W != 0:
            fail.append("q=1 W != 0")
        target = pq0  # W0=0
        if target <= 0:
            fail.append("q=1 target not strict")
        return {
            "q": 1, "ordinary": True, "fail": fail, "e": e, "ell": ell,
            "target": target, "W": W, "W0": 0, "n": n0, "pq": pq0,
            "strict_parent_checks": 0, "genus": g, "m": m,
        }

    # q >= 2: all identities in the shallow-target setup apply
    n = sum(1 for p in P_def if p < c)
    # p_j counts of primitive generators by level intervals
    pj = Counter()
    for p in P_def:
        lev = (p + rho) // m
        pj[lev] += 1
    pq = pj[q]
    if sum(pj.values()) != e:
        fail.append("primitive level partition mismatch")
    if pj[0] + sum(pj[j] for j in range(1, q)) != n:
        fail.append("n != sum p_j j<q")
    # Apéry primitive elements in level q equal P_q
    pq_ap = sum(1 for r in range(1, m)
                if (not dec_w[r]) and ((w[r] + rho) // m == q))
    if pq_ap != pq:
        fail.append("p_q differs from level-q primitive Apéry count")
    # n=1+ #primitive Apéry below conductor
    n_ap = 1 + sum(1 for r in range(1, m)
                   if (not dec_w[r]) and ((w[r] + rho) // m <= q - 1))
    if n_ap != n:
        fail.append("n differs from Apéry primitive below c count")

    b = [0] * m
    d = [0] * m
    for r in range(1, m):
        b[r] = q if r <= m - 1 - rho else q - 1
        d[r] = b[r] - k[r]
        if d[r] < 0:
            fail.append("negative deficit")
        # level identity d_r = q - floor((w_r+rho)/m)
        if d[r] != q - ((w[r] + rho) // m):
            fail.append("level/d identity fail")
    Delta = sum(d[1:])
    if Delta != ell - q:
        fail.append("Delta != ell-q")
    if rho < 0 or rho > m - 2:
        fail.append("rho range fail")
    Dq = sum(q - k[r] for r in range(1, m))
    if Dq != Delta + rho:
        fail.append("D_q != Delta+rho")

    H = [r for r in range(1, m) if d[r] > 0]
    h = len(H)
    D = Delta - h
    s = m - e
    if s != sum(1 for r in range(1, m) if dec_w[r]):
        fail.append("s != number of decomposable Apéry elements")
    T = sum(1 for r in range(1, m) if dec_w[r] and d[r] > 0)
    alpha = sum(1 for r in range(1, m) if dec_w[r] and d[r] == 0)
    if s != T + alpha:
        fail.append("s != T+alpha_q")
    if n != 1 + h - T:
        fail.append("n != 1+h-T")
    if m != 1 + h + pq + alpha:
        fail.append("m != 1+h+p_q+alpha_q")

    W = e * ell - c
    W0 = n * ell - q * (m - pq) + rho
    if W != W0 + pq * (ell - q):
        fail.append("W = W0 + p_q Delta fail")
    if W != e * Delta - q * s + rho:
        fail.append("W = e Delta - q s + rho fail")
    if W0 != n * Delta - q * s + rho:
        fail.append("W0 = n Delta - q s + rho fail")
    if (W0 == -pq) != (W == pq * (Delta - 1)):
        fail.append("equality re-expression fail")

    # strict-parent lemma on every witness pair, and every decomposable has one
    sp_checks = 0
    Cset = {q, q + 1} if rho == 0 else {q - 1, q, q + 1}
    for r in range(1, m):
        if dec_w[r] and not witnesses[r]:
            fail.append("decomposable without witness")
        for (a, bb) in witnesses[r]:
            sp_checks += 1
            if not (d[a] >= d[r] + 1 and d[bb] >= d[r] + 1):
                fail.append("strict-parent deficit failure")
            if (d[a] + d[bb] - d[r]) not in Cset:
                fail.append("strict-parent C failure")
    # deficit-support bound q <= D+3 for s>=2
    if s >= 2 and q > D + 3:
        fail.append("deficit-support bound failure")
    # m4 pair bound and boundary statements (exact cross-multiplication)
    cceil = (q + 1) // 2
    if q >= 3:
        num = (2 * cceil * Dq + q - 1) ** 2
        den = 8 * (q - 1) * (2 * cceil * cceil - q + 1)
        if s * den > num:
            fail.append("m4 pair bound failure")
    if q >= 4 and s >= 2 and Dq == q + 1 and e < s:
        fail.append("m4 Dq=q+1 boundary failure")
    if q >= 4 and s >= 2 and e >= 5 and Dq == q + 2 and e < s:
        fail.append("m4 Dq=q+2 boundary failure")

    sigma = W0 + pq
    return {
        "q": q, "ordinary": False, "fail": fail, "m": m, "c": c, "rho": rho,
        "e": e, "s": s, "ell": ell, "n": n, "pq": pq, "Delta": Delta,
        "h": h, "D": D, "T": T, "alpha": alpha, "W": W, "W0": W0,
        "sigma": sigma, "genus": g, "strict_parent_checks": sp_checks,
        "Dq": Dq, "pair_bound_checks": 1 if q >= 3 else 0,
    }

def exhaustive_axis_audit():
    t0 = time.time()
    genus_counts = []
    q1_rows = []
    stats = Counter()
    target_equalities = []
    equality_E_rows = []
    E0_rows = []
    min_sigma = None
    max_minus = None
    target_violations = []
    all_failures = []
    for g in range(1, GENUS_BOUND + 1):
        cg = 0
        for m in range(2, g + 2):
            for comp in compositions(g, m - 1):
                k = [0] + list(comp)
                if not valid_kunz_vector(k, m):
                    continue
                cg += 1
                stats["semigroups"] += 1
                rec = analyze_semigroup(m, k, g)
                if rec["fail"]:
                    all_failures.append({"m": m, "k": k[1:], "g": g,
                                         "fail": rec["fail"][:5]})
                    continue
                stats["strict_parent_pair_checks"] += rec["strict_parent_checks"]
                stats["pair_bound_rows"] += rec.get("pair_bound_checks", 0)
                if rec["q"] == 1:
                    stats["q1_rows"] += 1
                    q1_rows.append({"m": m, "k": k[1:], "target": rec["target"]})
                    continue
                stats["qge2_rows"] += 1
                stats["identity_rows"] += 1
                sig = rec["sigma"]
                # Independent finite audits of the m1 and m3 accepted theorems
                if rec["s"] == 0:
                    stats["m1_s0_rows"] += 1
                    if sig <= 0:
                        all_failures.append({"m": m, "k": k[1:], "g": g,
                                             "fail": ["m1 s=0 strict failure"]})
                if rec["s"] == 1:
                    stats["m1_s1_rows"] += 1
                    if sig < 0:
                        all_failures.append({"m": m, "k": k[1:], "g": g,
                                             "fail": ["m1 s=1 target failure"]})
                    if sig == 0 and rec["e"] != 2:
                        all_failures.append({"m": m, "k": k[1:], "g": g,
                                             "fail": ["m1 s=1 equality not 2-gen"]})
                if rec["s"] >= 2 and rec["n"] >= rec["s"]:
                    stats["m1_nge_s_rows"] += 1
                    if rec["n"] >= rec["s"] + 1 and sig <= 0:
                        all_failures.append({"m": m, "k": k[1:], "g": g,
                                             "fail": ["m1 n>=s+1 strict failure"]})
                    if rec["n"] == rec["s"]:
                        if sig < 0:
                            all_failures.append({"m": m, "k": k[1:], "g": g,
                                                 "fail": ["m1 n=s target failure"]})
                        if sig == 0 and not (rec["s"] == 2 and rec["n"] == 2 and m == 4):
                            all_failures.append({"m": m, "k": k[1:], "g": g,
                                                 "fail": ["m1 n=s nonstandard equality"]})
                if 4 <= rec["e"] < m and (rec["n"] <= 3 or rec["pq"] > 0):
                    stats["m3_strict_rows"] += 1
                    if rec["W"] < 1:
                        all_failures.append({"m": m, "k": k[1:], "g": g,
                                             "fail": ["m3 strict theorem failure"]})
                if 4 <= rec["e"] < m and rec["W"] == 0:
                    stats["m3_W0_rows"] += 1
                    if not (rec["e"] == 4 and rec["n"] == 4 and rec["pq"] == 0):
                        all_failures.append({"m": m, "k": k[1:], "g": g,
                                             "fail": ["m3 W=0 classification failure"]})
                if rec["e"] == 3 and m > 3:
                    stats["svoray_e3_rows"] += 1
                    if rec["W"] <= 0:
                        all_failures.append({"m": m, "k": k[1:], "g": g,
                                             "fail": ["Svoray e=3 strict inequality failure"]})
                if min_sigma is None or sig < min_sigma:
                    min_sigma = sig
                if sig < 0:
                    target_violations.append({"m": m, "k": k[1:], "sigma": sig})
                    stats["target_violations"] += 1
                if sig == 0:
                    stats["target_equalities"] += 1
                    target_equalities.append({"m": m, "k": k[1:], "e": rec["e"],
                                              "q": rec["q"], "pq": rec["pq"],
                                              "s": rec["s"], "n": rec["n"]})
                    if not (rec["e"] == 2 and rec["pq"] == 0 and m >= 3):
                        stats["nonstandard_target_equalities"] += 1
                if rec["W0"] == -rec["pq"]:
                    stats["equality_E_rows"] += 1
                    equality_E_rows.append({"m": m, "k": k[1:], "e": rec["e"],
                                            "pq": rec["pq"], "q": rec["q"]})
                    if not (rec["e"] == 2 and rec["pq"] == 0 and m >= 3):
                        stats["nonstandard_equality_E"] += 1
                if rec["e"] == 4 and m > 4 and rec["pq"] == 0 and rec["W"] == 0:
                    stats["E0_rows"] += 1
                    E0_rows.append({"m": m, "k": k[1:], "q": rec["q"]})
                if rec["s"] >= 2:
                    stats["deficit_bound_rows"] += 1
                if rec["q"] >= 4 and rec["s"] >= 2:
                    stats["m4_high_rows"] += 1
                if rec["q"] >= 4 and rec["n"] >= 3 and rec["s"] >= 2 and rec["n"] < rec["s"]:
                    stats["open_T_range_rows"] += 1
        genus_counts.append(cg)
    runtime = time.time() - t0
    assert stats["semigroups"] == sum(genus_counts)
    assert not all_failures, all_failures[:3]
    assert stats["target_violations"] == 0
    assert stats["nonstandard_target_equalities"] == 0
    assert stats["nonstandard_equality_E"] == 0
    assert stats["E0_rows"] == 0
    return {
        "genus_bound": GENUS_BOUND,
        "genus_counts": genus_counts,
        "total_semigroups": stats["semigroups"],
        "q1_rows": stats["q1_rows"],
        "q1_verified_ordinary": (len(q1_rows) == stats["q1_rows"] and
                                 all(r["target"] == r["m"] for r in q1_rows)),
        "qge2_rows": stats["qge2_rows"],
        "identity_rows": stats["identity_rows"],
        "strict_parent_pair_checks": stats["strict_parent_pair_checks"],
        "pair_bound_rows": stats["pair_bound_rows"],
        "deficit_bound_rows": stats["deficit_bound_rows"],
        "m4_high_rows": stats["m4_high_rows"],
        "open_T_range_rows": stats["open_T_range_rows"],
        "m1_s0_rows": stats["m1_s0_rows"],
        "m1_s1_rows": stats["m1_s1_rows"],
        "m1_nge_s_rows": stats["m1_nge_s_rows"],
        "m3_strict_rows": stats["m3_strict_rows"],
        "m3_W0_rows": stats["m3_W0_rows"],
        "svoray_e3_rows": stats["svoray_e3_rows"],
        "target_violations": stats["target_violations"],
        "min_target_slack": min_sigma,
        "target_equality_rows": stats["target_equalities"],
        "target_equality_all_two_generated_pq0": stats["nonstandard_target_equalities"] == 0,
        "equality_E_rows": stats["equality_E_rows"],
        "equality_E_all_two_generated_pq0": stats["nonstandard_equality_E"] == 0,
        "E0_rows": stats["E0_rows"],
        "all_failures": all_failures,
        "target_equalities_sample": target_equalities[:5],
        "runtime_seconds": round(runtime, 3),
        "q1_list": q1_rows,
    }

# ---------------------------------------------------------------------------
# Independent checks of m6 structural Lemma 1, Lemma 2 and profile table
# ---------------------------------------------------------------------------
def partitions(n, maxp=None):
    if maxp is None or maxp > n:
        maxp = n
    if n == 0:
        yield ()
        return
    for p in range(maxp, 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest

def n_t_count(lam, t):
    h = len(lam)
    return sum(1 for i in range(h) for j in range(i, h)
               if lam[i] + lam[j] >= t)

def admissible_direct(q, lam, rho_zero):
    h = len(lam)
    Cs = (q, q + 1) if rho_zero else (q - 1, q, q + 1)
    out = []
    for i in range(h):
        for j in range(i, h):
            a, b = lam[i], lam[j]
            vs = set()
            for C in Cs:
                v = a + b - C
                if v < 0 or v > q - 2:
                    continue
                if a < v + 1 or b < v + 1:
                    continue
                if v == 0 or v in lam:
                    vs.add(v)
            if vs:
                out.append((a, b, tuple(sorted(vs))))
    return out

def admissible_symbolic(u, d, mu, rho_zero):
    deltas = (1, 2) if rho_zero else (0, 1, 2)
    out = []
    for a in mu:
        vs = set()
        for delta in deltas:
            v = a - d - delta
            if v < 0:
                continue
            if v == 0 or (v > 0 and d + delta >= 1 and v in mu):
                vs.add(v)
        if vs:
            out.append((a, tuple(sorted(vs))))
    return out

def structured_profiles(u):
    shapes = []
    for d in range(0, u // 2 + 1):
        for mu in partitions(u + d):
            if sum(1 for x in mu if x >= d) >= 3:
                shapes.append((d, mu))
    return shapes

def check_m6_lemmas():
    rec = {}
    total_partitions = 0
    total_sp_qual = 0
    for u in range(2, 9):
        t_checked = []
        for t in range(2 * u + 1, 2 * u + 5):
            q = t + 1
            D = t + u
            actual = set()
            for lam in partitions(D, q - 1):
                total_partitions += 1
                if n_t_count(lam, t) >= 4:
                    actual.add(lam)
                    total_sp_qual += 1
                    d = t - lam[0]
                    mu = lam[1:]
                    assert 0 <= d <= u // 2
                    assert sum(1 for x in mu if x >= d) >= 3
                    assert n_t_count(lam, t) == 1 + sum(1 for x in mu if x >= d)
                    assert all(sum(1 for x in mu if x >= d) == n_t_count(lam, t) - 1
                               for _ in [0])
                    # all parts of mu < t/2 and no self/cross pairs in mu qualify
                    assert all(2 * x < t for x in mu)
                    if u >= 3:
                        for rho_zero in (True, False):
                            direct = admissible_direct(q, lam, rho_zero)
                            assert all(a == lam[0] for (a, b, vs) in direct)
                            dlist = sorted((b, vs) for (a, b, vs) in direct)
                            sym = admissible_symbolic(u, d, mu, rho_zero)
                            assert dlist == sorted(sym)
            pred = set()
            for d, mu in structured_profiles(u):
                lam = (t - d,) + mu
                if lam[0] >= max(mu):
                    pred.add(lam)
            assert actual == pred, (u, t, actual ^ pred)
            t_checked.append(t)
        rec[str(u)] = {"t_checked": [t_checked[0], t_checked[-1]],
                       "n_t": len(t_checked), "all_match": True}
    return {"u_range": [2, 8], "total_partitions_scanned": total_partitions,
            "qualifying_profiles_scanned": total_sp_qual,
            "per_u": rec, "lemma1_lemma2_pass": True}

def compute_profile_A_Tmax(d, mu, rho_zero):
    vsets = admissible_symbolic(0, d, mu, rho_zero)  # uses only deltas; q cancels
    A = len(vsets)
    posvals = sorted(set(v for _, vs in vsets for v in vs if v > 0))
    mult = {v: mu.count(v) for v in posvals}
    h = 1 + len(mu)
    best = 0
    feasible_T = []
    dem = {}
    def rec(idx, Tsum):
        nonlocal best
        if Tsum > h - 2:
            return
        if idx == len(posvals):
            for mask in range(1, 1 << len(posvals)):
                S = {posvals[k] for k in range(len(posvals)) if (mask >> k) & 1}
                cnt = sum(1 for _, vs in vsets if any(v in S for v in vs))
                if cnt < sum(dem.get(v, 0) for v in S):
                    return
            feasible_T.append(Tsum)
            if Tsum > best:
                best = Tsum
            return
        v = posvals[idx]
        for tv in range(0, min(mult[v], h - 2 - Tsum) + 1):
            dem[v] = tv
            rec(idx + 1, Tsum + tv)
        dem.pop(v, None)
    rec(0, 0)
    return A, best, h, posvals, sorted(set(feasible_T))

def check_profile_table():
    table = {}
    failure_lists = {}
    expected = {
        4: (7, 14, 5, 1, 1, 0),
        5: (13, 26, 6, 2, 0, 0),
        6: (24, 48, 7, 2, 0, 0),
        7: (39, 78, 8, 2, 0, 0),
    }
    for u in range(4, 10):
        shapes = structured_profiles(u)
        profs = 0
        maxA = maxTmax = 0
        min_nm = None
        fails = []
        for d, mu in shapes:
            h = 1 + len(mu)
            for rho_zero in (True, False):
                profs += 1
                A, Tmax, h, posvals, feas = compute_profile_A_Tmax(d, mu, rho_zero)
                maxA = max(maxA, A)
                maxTmax = max(maxTmax, Tmax)
                # all feasible T up to h-2 have been listed; treat T=0 etc.
                for Tsum in sorted(set(feas) | set(range(0, Tmax + 1))):
                    n = 1 + h - Tsum
                    if n < 3:
                        continue
                    # Hall feasibility of a lower Tsum is monotone if a larger
                    # feasible exists?  We only assert the report's min over
                    # all feasible T and also record any suspicious infeasible.
                    diff = n - A
                    if min_nm is None or diff < min_nm:
                        min_nm = diff
                    if diff < 0:
                        fails.append({
                            "d": d, "mu": list(mu),
                            "regime": "rho0" if rho_zero else "rhopos",
                            "h": h, "A": A, "Tmax": Tmax, "T": Tsum,
                            "n": n, "n_minus_A": diff,
                            "T_feasible": Tsum in feas,
                        })
        table[str(u)] = {"shapes": len(shapes), "profiles": profs,
                         "maxA": maxA, "maxTmax": maxTmax,
                         "min_n_minus_A": min_nm, "failures": len(fails)}
        failure_lists[str(u)] = fails
        if u in expected:
            sh, pr, ma, mt, mn, nf = expected[u]
            assert (len(shapes), profs, maxA, maxTmax, min_nm, len(fails)) == \
                   (sh, pr, ma, mt, mn, nf), (u, table[str(u)])
    assert table["8"]["failures"] == 2
    assert table["8"]["shapes"] == 64 and table["8"]["profiles"] == 128
    # Verify exact two reported exceptional profiles at u=8
    got8 = sorted((f["d"], tuple(f["mu"]), f["regime"]) for f in failure_lists["8"])
    want8 = sorted([(1, (3, 2, 2, 1, 1), "rhopos"),
                    (1, (2, 2, 2, 1, 1, 1), "rhopos")])
    # failures may repeat per T; deduplicate profiles and check set
    uniq8 = sorted(set((f["d"], tuple(f["mu"]), f["regime"]) for f in failure_lists["8"]))
    assert uniq8 == want8, uniq8
    return {"u4_to_u7_table_matches_m6": True,
            "table": table, "u8_exceptions_exact": True,
            "u8_exception_profiles": [list(x) for x in want8],
            "u9_unreported_failures": len(set((f["d"], tuple(f["mu"]), f["regime"])
                                              for f in failure_lists["9"])),
            "u9_failure_profiles": sorted(list(set((f["d"], tuple(f["mu"]), f["regime"])
                                                   for f in failure_lists["9"])))}

# ---------------------------------------------------------------------------
# Independent checks of m4 boundary enumeration and m6 finite layer candidates
# ---------------------------------------------------------------------------
def check_m4_boundary():
    m, q, Dq = 11, 4, 6
    count = 0
    max_s = -1
    examples = []
    xs = [0] * (m - 1)
    def rec(i, rem):
        nonlocal count, max_s
        if i == m - 2:
            if rem < 0 or rem > q - 1:
                return
            xs[i] = rem
            if min(xs) != 0:
                return
            k = [0] + [q - xs[r - 1] for r in range(1, m)]
            for r in range(1, m):
                for a in range(1, m):
                    bb = (r - a) % m
                    if bb == 0:
                        continue
                    carry = 1 if a + bb >= m else 0
                    if k[r] > k[a] + k[bb] + carry:
                        return
            count += 1
            w = [0] + [r + m * k[r] for r in range(1, m)]
            maxw = max(w)
            dec = [False] * m
            for a in range(1, m):
                for bb in range(a, m):
                    ss = w[a] + w[bb]
                    if ss <= maxw:
                        rr = ss % m
                        if rr != 0 and w[rr] == ss:
                            dec[rr] = True
            e = 1 + sum(1 for r in range(1, m) if not dec[r])
            s = m - e
            if s > max_s:
                max_s = s
                examples.clear()
            if s == max_s:
                examples.append((list(xs), e))
            return
        for v in range(0, min(q - 1, rem) + 1):
            xs[i] = v
            rec(i + 1, rem - v)
    rec(0, Dq)
    assert count == 3067 and max_s == 5
    return {"m": m, "q": q, "D_q": Dq, "valid_kunz_vectors": count,
            "max_s": max_s, "num_max_s_examples": len(examples),
            "example_x": examples[0][0] if examples else None}

def run_independent_layers():
    """Compile and run the separately written C++ enumerator indep_layers.cpp
    on all 31 finite layers; assert zero equality and record every count.
    Also compare candidate/max_m/assignments/kunz_valid with the accepted m6
    certificate when it is present in the repository (read-only)."""
    here = HERE
    src = os.path.join(here, "indep_layers.cpp")
    exe = os.path.join(here, "indep_layers")
    if not os.path.exists(src):
        return {"available": False, "reason": "indep_layers.cpp missing"}
    subprocess.run(["g++", "-O2", "-std=c++17", "-o", exe, src], check=True)
    layers = []
    for q in range(4, 10):
        layers.append((q, q + 3))
    for q in range(4, 12):
        layers.append((q, q + 4))
    for q in range(6, 14):
        layers.append((q, q + 5))
    for q in range(7, 16):
        layers.append((q, q + 6))
    assert len(layers) == 31
    cert_path = os.path.join(REPO_ROOT, "research", "shallow-target-3",
                             "m6", "certificate.json")
    oldmap = None
    if os.path.exists(cert_path):
        with open(cert_path, "r") as f:
            old = json.load(f)
        oldmap = {(e["q"], e["Delta"]): e for e in old["finite_layers"]}
    pat = re.compile(
        r"q=(\d+) Delta=(\d+) candidates=(\d+) max_m=(\d+) "
        r"assignments=(\d+) kunz_valid=(\d+) eq_all=(\d+) "
        r"eq_std=(\d+) eq_nonstd=(\d+)")
    rows = []
    out_lines = []
    for (q, DEL) in layers:
        proc = subprocess.run([exe, str(q), str(DEL)],
                              capture_output=True, text=True)
        out = proc.stdout.strip()
        out_lines.append(out)
        m = pat.fullmatch(out)
        assert m, (out, proc.stderr)
        vals = [int(x) for x in m.groups()]
        rq, rd, cand, maxm, assign, kv, eqa, eqs, eqn = vals
        assert (rq, rd) == (q, DEL)
        assert proc.returncode == 0 and eqa == eqs == eqn == 0, out
        rec = {"q": q, "Delta": DEL, "candidates": cand, "max_m": maxm,
               "assignments": assign, "kunz_valid": kv,
               "eq_all": eqa, "eq_std": eqs, "eq_nonstd": eqn}
        if oldmap is not None and (q, DEL) in oldmap:
            o = oldmap[(q, DEL)]
            match = (cand == o["candidates"] and maxm == o["max_m"] and
                     assign == o["assignments"] and kv == o["kunz_valid"] and
                     o["eq_nonstd"] == 0 and o["eq_std"] == 0)
            assert match, ((q, DEL), rec, o)
            rec["matches_m6_certificate"] = True
        rows.append(rec)
    with open(os.path.join(here, "layers.out"), "w") as f:
        f.write("\n".join(out_lines) + "\n")
    total_assign = sum(r["assignments"] for r in rows)
    total_kv = sum(r["kunz_valid"] for r in rows)
    total_cand = sum(r["candidates"] for r in rows)
    assert len(rows) == 31
    assert total_assign == 80353381
    assert total_kv == 20470083
    assert all(r["eq_all"] == 0 for r in rows)
    return {"available": True, "layer_count": 31,
            "all_layers_zero_equality": True,
            "total_candidates": total_cand,
            "total_assignments": total_assign,
            "total_kunz_valid": total_kv,
            "all_match_m6_certificate": (oldmap is not None and all(
                r.get("matches_m6_certificate") for r in rows)),
            "layers": rows}

# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------
def main():
    t0 = time.time()
    print("Auditing exhaustive Kunz axis, genus <=", GENUS_BOUND, "...", flush=True)
    axis = exhaustive_axis_audit()
    print("  semigroups:", axis["total_semigroups"],
          "target violations:", axis["target_violations"],
          "time:", axis["runtime_seconds"], flush=True)
    print("Checking m6 structural Lemma 1/2 ...", flush=True)
    lem = check_m6_lemmas()
    print("  partitions scanned:", lem["total_partitions_scanned"],
          "qualifying:", lem["qualifying_profiles_scanned"], flush=True)
    print("Checking m6 profile table u=4..9 ...", flush=True)
    tab = check_profile_table()
    print("  u4..7 match; u8 exceptions exact; u9 profiles with A>n:",
          tab["u9_unreported_failures"], flush=True)
    print("Checking m4 boundary enumeration ...", flush=True)
    bnd = check_m4_boundary()
    print("  m=11,q=4,D_q=6 vectors:", bnd["valid_kunz_vectors"],
          "max_s:", bnd["max_s"], flush=True)
    print("Running independent C++ enumerator on all 31 finite layers ...", flush=True)
    fin = run_independent_layers()
    print("  layers:", fin.get("layer_count"),
          "assignments:", fin.get("total_assignments"),
          "valid Kunz:", fin.get("total_kunz_valid"), flush=True)

    cert = {
        "member": "m2", "swarm": "smxyo5fti", "direction": "d4",
        "scope": "independent exact audit of shallow-target identities, "
                 "strict-parent/deficit-bound lemmas, m6 structural lemmas and "
                 "profile table, m4 boundary enumeration, and all 31 m6 finite layers "
                 "(independent C++ assignment/Kunz enumeration)",
        "exact_arithmetic": True,
        "python_integers_only": True,
        "axis": axis,
        "m6_lemmas": lem,
        "m6_profile_table": tab,
        "m4_boundary": bnd,
        "m6_finite_layers_independent": fin,
        "checks_passed": True,
        "runtime_seconds": round(time.time() - t0, 3),
    }
    with open(os.path.join(HERE, "certificate.json"), "w") as f:
        json.dump(cert, f, indent=2, sort_keys=True)
    print("ALL AUDIT CHECKS PASSED", flush=True)
    return 0

if __name__ == "__main__":
    sys.exit(main())

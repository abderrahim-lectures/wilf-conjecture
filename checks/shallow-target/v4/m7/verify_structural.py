#!/usr/bin/env python3
"""Exact verifier for direction d9 (member m7): minimal-counterexample
descent via the semigroup tree, conductor truncation and sharp boundary families.
All arithmetic is Python integer arithmetic; no floating point anywhere.
Run in this directory:  python3 verify_structural.py
Writes certificate.json and prints ALL STRUCTURAL EXACT CHECKS PASSED.
"""
import json, sys
from pathlib import Path

INF = 10**30

def apery_from_gens(gens):
    gens = sorted(set(int(g) for g in gens))
    m = gens[0]
    dist = [INF] * m
    dist[0] = 0
    import heapq
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d != dist[r]:
            continue
        for g in gens:
            nd = d + g
            nr = (r + g) % m
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    assert all(x < INF for x in dist)
    return dist

def minimal_gens(A):
    """Minimal generators of S from the Apéry list A (A[0]=0)."""
    m = len(A)
    P = [m]
    X = sorted(x for x in A if x > 0)
    Xs = set(X)
    for x in X:
        dec = False
        for y in X:
            if y >= x:
                break
            if (x - y) in Xs:
                dec = True
                break
        if not dec:
            P.append(x)
    return sorted(set(P))

def inv(A):
    m = len(A)
    assert m >= 2 and A[0] == 0
    for r, x in enumerate(A):
        assert x % m == r, (r, x, m)
    P = minimal_gens(A)
    Pset = set(P)
    e = len(P)
    c = max(A) - m + 1
    q = (c + m - 1) // m
    rho = q * m - c
    ell = sum(1 + (c - 1 - w) // m for w in A if w < c)
    n = sum(1 for p in P if p < c)
    ptop = e - n
    # level primitive counts: exact q>=2 convention d_q=sum(alpha)=m-p_q
    if q >= 2:
        alpha = [0] * (q + 1)
        alpha[0] = 1
        for x in A:
            if x == 0:
                continue
            j = (x + rho) // m
            if 1 <= j <= q - 1:
                alpha[j] += 1
            elif j == q and x not in Pset:
                alpha[q] += 1
        dq = sum(alpha)
        assert dq == m - ptop, (A, dq, m - ptop)
        W0 = n * ell - q * dq + rho
        Delta = ell - q
        F = W0 + ptop
        assert F == (q + 1) * ptop - (c - n * ell), (A, F)
        assert W0 == n * Delta - q * (m - e) + rho
    else:
        # project q=1 convention d_1=0, W0=W=0 (not used in q>=2 claims)
        W0 = 0
        F = W0 + ptop
        dq = 0
        Delta = ell - q
    W = e * ell - c
    if q >= 2:
        assert W == W0 + ptop * (ell - q)
        assert W == e * Delta - q * (m - e) + rho
    return dict(m=m, c=c, q=q, rho=rho, P=P, e=e, ell=ell, n=n, ptop=ptop,
                dq=dq, W=W, W0=W0, F=F, Delta=Delta, A=list(A))

# ---------- valid Kunz vectors (exact DFS) ----------
def kunz_rows(m, K):
    k = [0] * m
    out = []
    def dfs(s):
        if s == m:
            A = [0] + [r + m * k[r] for r in range(1, m)]
            out.append(A)
            return
        ub = K
        for i in range(1, s):
            j = s - i
            if j < i:
                break
            ub = min(ub, k[i] + k[j])
        for v in range(1, ub + 1):
            k[s] = v
            ok = True
            for i in range(1, s + 1):
                tot = i + s
                if tot > m:
                    t = tot - m
                    if t < s and k[i] + k[s] + 1 < k[t]:
                        ok = False
                        break
            if ok and 2 * s > m:
                t = 2 * s - m
                if t < s and 2 * k[s] + 1 < k[t]:
                    ok = False
            if ok:
                dfs(s + 1)
    dfs(1)
    return out

# ---------- numerical semigroup tree up to genus G ----------
def child_apery(A, x):
    m = len(A)
    B = list(A)
    r = x % m
    assert B[r] == x
    B[r] = x + m
    return B

def tree_edges(max_genus):
    res = []
    stack = [([0], 0)]
    seen = {tuple([0])}
    while stack:
        A, g = stack.pop()
        if g >= max_genus:
            continue
        if len(A) == 1:
            B = [0, 3]
            res.append((A, B, 1, g))
            if tuple(B) not in seen:
                seen.add(tuple(B))
                stack.append((B, g + 1))
            continue
        m = len(A)
        c = max(A) - m + 1
        P = minimal_gens(A)
        for x in P:
            if x >= c:
                if x == m:
                    B = [0] + [m + 1 + r for r in range(1, m + 1)]
                else:
                    B = child_apery(A, x)
                res.append((A, B, x, g))
                if tuple(B) not in seen:
                    seen.add(tuple(B))
                    stack.append((B, g + 1))
    return res

def truncate_at(A, Q):
    """U_Q = (S cap [0,Qm-rho)) union [Qm-rho,infinity); Apéry list."""
    m = len(A)
    c = max(A) - m + 1
    q = (c + m - 1) // m
    rho = q * m - c
    cQ = Q * m - rho
    return [A[r] if A[r] < cQ else cQ + ((r - cQ) % m) for r in range(m)]

def main():
    cert = {}
    # ---------------- 1. Kunz box m<=7, k<=6 ----------------
    rows = 0
    cgen_count = 0
    cgen_minF = None
    cgen_minW0 = None
    cgen_Feq0 = 0
    cgen_Fle1 = 0
    cgen_pq_zero = 0
    eq_rows = 0
    eq_with_pq_pos = 0
    target_violations = 0
    kunz_examples = {}
    for m in range(2, 8):
        for A in kunz_rows(m, 6):
            S = inv(A)
            rows += 1
            if S["q"] < 2:
                continue
            if S["F"] < 0:
                target_violations += 1
            if S["F"] == 0:
                eq_rows += 1
                if S["ptop"] > 0:
                    eq_with_pq_pos += 1
            # c minimal generator: c in Apéry and in P
            c_is_gen = (S["c"] in S["P"])
            if c_is_gen:
                assert S["q"] >= 2 and S["rho"] >= 1
                cgen_count += 1
                if S["ptop"] == 0:
                    cgen_pq_zero += 1
                if cgen_minF is None or S["F"] < cgen_minF:
                    cgen_minF = S["F"]
                    kunz_examples["cgen_minF"] = {
                        "m": S["m"], "c": S["c"], "q": S["q"], "rho": S["rho"],
                        "n": S["n"], "e": S["e"], "ptop": S["ptop"],
                        "ell": S["ell"], "W0": S["W0"], "F": S["F"], "A": A}
                if cgen_minW0 is None or S["W0"] < cgen_minW0:
                    cgen_minW0 = S["W0"]
                if S["F"] == 0:
                    cgen_Feq0 += 1
                if S["F"] <= 1:
                    cgen_Fle1 += 1
    assert target_violations == 0
    assert cgen_pq_zero == 0
    assert cgen_Feq0 == 0, "Type I parent candidate found"
    assert cgen_Fle1 == 0, "c-minimal-generator F<=1 found"
    assert cgen_minF >= 2 and cgen_minW0 >= 1
    cert["kunz_box"] = {
        "range": "2<=m<=7, 1<=k_r<=6",
        "valid_rows": rows,
        "target_violations": target_violations,
        "equality_F0_rows": eq_rows,
        "equality_F0_with_ptop_pos": eq_with_pq_pos,
        "c_minimal_generator_rows": cgen_count,
        "cgen_ptop_zero": cgen_pq_zero,
        "cgen_F0_rows": cgen_Feq0,
        "cgen_Fle1_rows": cgen_Fle1,
        "cgen_min_F": cgen_minF,
        "cgen_min_W0": cgen_minW0,
        "cgen_minF_example": kunz_examples.get("cgen_minF"),
    }

    # ---------------- 2. tree edges genus<=20 ----------------
    GE = 20
    edges = tree_edges(GE)
    cache = {}
    def get(A):
        t = tuple(A)
        if t not in cache:
            cache[t] = inv(A)
        return cache[t]
    edge_checked = 0
    edge_fail = 0
    trunc_checked = 0
    trunc_fail = 0
    r0_lowparent_checked = 0
    r0_lowparent_minFS = None
    r0_lowparent_FS0 = 0
    typeI_edges = 0
    typeII_edges = 0
    neg_edges = 0
    min_dF = None
    edge_example = None
    for A, B, x, g in edges:
        if len(A) <= 1 or len(B) <= 1:
            continue
        P = get(A); S = get(B)
        if x == P["m"] or P["q"] < 2:
            continue
        edge_checked += 1
        q = P["q"]
        delta = x - P["c"]
        kappa = sum(1 for y in P["P"] if P["c"] <= y < x)
        r = S["e"] - P["e"] + 1
        eps = S["q"] - q
        assert r in (0, 1) and eps in (0, 1)
        pred = (delta * (P["n"] - 1) + kappa * (P["ell"] + delta - q - 1)
                + (q + 1) * (r - 1) - 1 + eps * S["ptop"])
        actual = S["F"] - P["F"]
        if pred != actual:
            edge_fail += 1
        assert pred == actual, (A, B, x, pred, actual)
        assert delta * (P["n"] - 1) >= 0
        assert kappa * (P["ell"] + delta - q - 1) >= 0
        assert eps * S["ptop"] >= 0
        if min_dF is None or actual < min_dF:
            min_dF = actual
            edge_example = {"parent_A": A, "child_B": B, "x": x, "q": q,
                            "r": r, "delta": delta, "dF": actual}
        if actual < 0:
            neg_edges += 1
        # Type I / II boundary (would be a minimal-genus counterexample edge)
        if 0 <= P["F"] and S["F"] < 0:
            if r == 1:
                typeI_edges += 1
            else:
                typeII_edges += 1
        # r=0 low-parent boundary: min child F
        if r == 0 and 0 <= P["F"] <= q + 1:
            r0_lowparent_checked += 1
            if r0_lowparent_minFS is None or S["F"] < r0_lowparent_minFS:
                r0_lowparent_minFS = S["F"]
            if S["F"] == 0:
                r0_lowparent_FS0 += 1
        # truncation formula (only if q>=3)
        if q >= 3:
            T_A = truncate_at(A, q - 1)
            T = inv(T_A)
            # exact m2 truncation formula
            a = sum(1 for y in P["P"] if (q - 1) * P["m"] - P["rho"] <= y < P["c"])
            # p_{q-1} directly by level interval
            lo = (q - 1) * P["m"] - P["rho"]
            a = sum(1 for y in P["P"] if lo <= y < P["c"])
            b = P["ptop"]
            alpha_q = None
            # alpha_q = |X_q \ P|; derive from d_q = 1+sum alpha_i+alpha_q
            # compute directly from Apéry
            Pset = set(P["P"])
            alpha_q = 0
            for w in A:
                if w == 0:
                    continue
                if P["c"] <= w < P["c"] + P["m"] and w not in Pset:
                    alpha_q += 1
            H = P["m"] - b - alpha_q
            assert P["ell"] - H == T["ell"]
            pred_tr = q * a + (q + 1) * alpha_q + (1 - P["n"]) * H - a * T["ell"]
            actual_tr = T["F"] - P["F"]
            trunc_checked += 1
            if pred_tr != actual_tr:
                trunc_fail += 1
            assert pred_tr == actual_tr, (A, T_A, pred_tr, actual_tr)
    assert edge_checked > 92000 and trunc_checked > 40000
    assert edge_fail == 0 and trunc_fail == 0
    assert typeI_edges == 0 and typeII_edges == 0
    assert r0_lowparent_checked > 0 and r0_lowparent_minFS == 0
    cert["tree_box"] = {
        "max_genus": GE,
        "edges_checked": edge_checked,
        "nodes_in_cache": len(cache),
        "edge_formula_failures": edge_fail,
        "negative_F_edges": neg_edges,
        "min_edge_dF": min_dF,
        "min_edge_example": edge_example,
        "minimal_genus_counterexample_typeI_edges": typeI_edges,
        "minimal_genus_counterexample_typeII_edges": typeII_edges,
        "r0_edges_with_0_le_FP_le_q_plus_1": r0_lowparent_checked,
        "r0_lowparent_min_FS": r0_lowparent_minFS,
        "r0_lowparent_FS_eq_0": r0_lowparent_FS0,
        "truncations_checked": trunc_checked,
        "truncation_formula_failures": trunc_fail,
        "cgen_min_F_in_box": min([v["F"] for v in cache.values()
                                  if v["q"] >= 2 and v["c"] in v["P"]]),
    }

    # ---------------- 3. infinite sharp boundary families ----------------
    famA = []
    famB = []
    for m in range(4, 81):
        # Family A: c-gen semigroup with F=2
        c = m * m - 2 * m - 1
        A = [0] + [r * (m + 1) for r in range(1, m - 1)] + [c]
        # index check: r=1..m-2 gets r(m+1); r=m-1 gets c
        assert len(A) == m and A[0] == 0
        for r in range(1, m - 1):
            assert A[r] == r * (m + 1) and A[r] % m == r
        assert A[m - 1] == c and c % m == m - 1
        P = inv(A)
        q = m - 2
        assert P["m"] == m and P["c"] == c and P["q"] == q and P["rho"] == 1
        assert P["P"] == [m, m + 1, c], (m, P["P"])
        assert P["n"] == 2 and P["ptop"] == 1 and P["e"] == 3
        assert P["ell"] == q * (q + 1) // 2
        assert P["W0"] == 1 and P["F"] == 2
        famA.append({"m": m, "c": c, "q": q, "ell": P["ell"], "W0": P["W0"], "F": P["F"]})
        # Family B: F=1 parent whose r=0 child is <m,m+1> with F=0
        u = m * m - m - 1
        AB = [0] + [r * (m + 1) for r in range(1, m - 1)] + [u]
        assert len(AB) == m
        PB = inv(AB)
        cB = m * (m - 2)
        assert PB["m"] == m and PB["c"] == cB and PB["q"] == q and PB["rho"] == 0
        assert PB["P"] == [m, m + 1, u], (m, PB["P"])
        assert PB["n"] == 2 and PB["ptop"] == 1 and PB["W0"] == 0 and PB["F"] == 1
        assert u in PB["P"] and PB["c"] <= u < PB["c"] + m
        # child removes u; its Apéry is recorded directly
        childA = list(AB)
        childA[m - 1] = u + m
        CS = inv(childA)
        assert CS["c"] == u + 1 == m * (m - 1)
        assert CS["P"] == [m, m + 1]
        assert CS["W0"] == 0 and CS["F"] == 0 and CS["ptop"] == 0
        # verify edge data r=0, parent F=1, child F=0
        delta = u - PB["c"]
        kappa = sum(1 for y in PB["P"] if PB["c"] <= y < u)
        r_edge = CS["e"] - PB["e"] + 1
        eps = CS["q"] - PB["q"]
        assert r_edge == 0 and delta >= 0 and kappa >= 0 and eps in (0, 1)
        pred = (delta * (PB["n"] - 1) + kappa * (PB["ell"] + delta - PB["q"] - 1)
                + (PB["q"] + 1) * (r_edge - 1) - 1 + eps * CS["ptop"])
        assert pred == CS["F"] - PB["F"] == -1
        famB.append({"m": m, "c_parent": PB["c"], "x": u, "q": PB["q"],
                     "F_parent": PB["F"], "F_child": CS["F"], "r": r_edge})
    cert["sharp_families"] = {
        "family_A_checked_m_range": "4..80",
        "family_A": famA[0],
        "family_A_last": famA[-1],
        "family_A_all_F2": all(z["F"] == 2 for z in famA),
        "family_B_checked_m_range": "4..80",
        "family_B": famB[0],
        "family_B_last": famB[-1],
        "family_B_all_parentF1_childF0": all(z["F_parent"] == 1 and z["F_child"] == 0 for z in famB),
    }

    # ---------------- 4. n=1 parents: all tree children have F>=0 ----------------
    n1_checked = 0
    n1_minF = None
    n1_negative = 0
    # P = {0,m,...,(q-1)m} U [c,inf), c=qm-rho, 0<=rho<=m-2
    for m in range(2, 16):
        for q in range(2, 9):
            for rho in range(0, m - 1):
                c = q * m - rho
                A = [0] + [c + ((r - c) % m) for r in range(1, m)]
                # minimal generators above c: nonmultiples of m in [c,c+m)
                Pq = [x for x in range(c, c + m) if x % m != 0]
                for x in Pq:
                    B = list(A)
                    B[x % m] = x + m
                    S = inv(B)
                    if S["q"] < 2:
                        continue
                    n1_checked += 1
                    if n1_minF is None or S["F"] < n1_minF:
                        n1_minF = S["F"]
                    if S["F"] < 0:
                        n1_negative += 1
    assert n1_negative == 0 and n1_minF == 0
    cert["n1_parents"] = {
        "checked_children": n1_checked,
        "m_range": "2..15", "q_range": "2..8", "rho_range": "0..m-2",
        "min_child_F": n1_minF,
        "negative_child_F": n1_negative,
    }

    # ---------------- write certificate ----------------
    out = Path(__file__).with_name("certificate.json")
    out.write_text(json.dumps(cert, indent=2, sort_keys=True) + "\n")
    print("ALL STRUCTURAL EXACT CHECKS PASSED")
    print("kunz rows:", cert["kunz_box"]["valid_rows"],
          "cgen:", cert["kunz_box"]["c_minimal_generator_rows"],
          "cgen minF:", cert["kunz_box"]["cgen_min_F"],
          "cgen minW0:", cert["kunz_box"]["cgen_min_W0"])
    print("tree edges:", cert["tree_box"]["edges_checked"],
          "truncations:", cert["tree_box"]["truncations_checked"],
          "TypeI:", cert["tree_box"]["minimal_genus_counterexample_typeI_edges"],
          "TypeII:", cert["tree_box"]["minimal_genus_counterexample_typeII_edges"])
    print("r=0 low-parent edges:", cert["tree_box"]["r0_edges_with_0_le_FP_le_q_plus_1"],
          "min FS:", cert["tree_box"]["r0_lowparent_min_FS"],
          "count FS=0:", cert["tree_box"]["r0_lowparent_FS_eq_0"])
    print("sharp families m=4..80 verified; n=1 children:", n1_checked,
          "min F:", n1_minF)

if __name__ == "__main__":
    main()

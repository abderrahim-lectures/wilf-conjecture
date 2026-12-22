#!/usr/bin/env python3
"""Exact integer verifier for m8 direction d5.

It checks the slack identities and implication criteria relating target (T),
(C1) e*D_q >= s*q, (C2) Criterion (C), and the (C3) downset inequality.
No floating point is used.  Run with --write to regenerate certificate.json;
without arguments it recomputes everything and compares with that file.
"""
import json
import os
import sys
from itertools import product

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_PATH = os.path.join(HERE, "certificate.json")


def kunz_valid(k, m):
    """Kunz inequalities for proper numerical semigroup multiplicity m."""
    for i in range(1, m):
        for j in range(i, m):
            s = i + j
            if s < m:
                if k[i - 1] + k[j - 1] < k[s - 1]:
                    return False
            elif s > m:  # s == m imposes only k_i+k_j+1 >= k_0 = 0
                if k[i - 1] + k[j - 1] + 1 < k[s - m - 1]:
                    return False
    return True


def semigroup_data(m, k):
    """All invariants used below, computed exactly from Kunz coordinates k_1..k_{m-1}."""
    assert len(k) == m - 1 and all(x >= 1 for x in k)
    w = [0] + [i + m * k[i - 1] for i in range(1, m)]
    F = max(w) - m
    c = F + 1

    def inS(x):
        return x >= 0 and x >= w[x % m]

    L = [x for x in range(c) if inS(x)]
    P = []
    # Every minimal generator is at most F+m = max(w).
    for x in range(1, max(w) + 1):
        if not inS(x):
            continue
        decomposable = False
        for a in range(1, x // 2 + 1):
            if inS(a) and inS(x - a):
                decomposable = True
                break
        if not decomposable:
            P.append(x)

    q = max(k)
    rho = q * m - c
    assert 0 <= rho < m
    Pq = [x for x in P if c <= x < c + m]
    p = len(Pq)
    n = sum(1 for x in P if x < c)
    e = len(P)
    s = m - e
    dq = m - p
    assert s == dq - n

    Delta = len(L) - q                 # |L|-q = sum Apéry deficits
    D_q = Delta + rho                  # sum_i (q-k_i)
    W = e * len(L) - c
    W0 = n * len(L) - c + q * p
    Tslack = W0 + p                    # target: Tslack >= 0
    C1slack = e * D_q - q * s          # (C1): C1slack >= 0
    # Equivalent W-lower-bound form of T
    assert Tslack == W - p * (Delta - 1)

    # Profile invariants, valid for q >= 2.
    profile_ok = q >= 2
    alpha = None
    Sigma = D_alpha = None
    C2slack = H = None
    if profile_ok:
        alpha = [0] * (q + 1)
        alpha[0] = 1
        top = set(Pq)
        for r in range(1, m):
            x = w[r]
            j = (x + rho) // m
            if j < q:
                alpha[j] += 1
            else:
                assert j == q
                if x not in top:
                    alpha[q] += 1
        assert 1 + sum(alpha[1:q + 1]) == dq
        Sigma = sum(alpha[1:q])
        D_alpha = sum((q - 1 - i) * alpha[i] for i in range(1, q - 1))
        assert len(L) == q + Sigma + D_alpha
        assert m == 1 + Sigma + alpha[q] + p
        assert s == 1 + Sigma + alpha[q] - n
        assert Tslack == ((n - 1) * q + (n - q) * Sigma + n * D_alpha
                          - q * alpha[q] + rho + p)
        C2slack = e * D_alpha + q * (n - 1) + rho - q * alpha[q]
        H = (n - q) * Sigma + p * (1 - D_alpha)
        assert C2slack - Tslack == -H

    K = p * (D_q - 1) + (n - 1) * rho          # C1slack - Tslack
    J = p * (1 - Delta) - (e - 1) * rho        # Tslack bound - C1 bound = -K
    assert K == -J
    assert C1slack - Tslack == K
    if profile_ok:
        assert C1slack - C2slack == (e - 1) * rho + (e - q) * Sigma

    return {
        "m": m, "k": list(k), "w": w, "F": F, "c": c, "q": q, "rho": rho,
        "P": P, "Pq": Pq, "L": L, "n": n, "p": p, "e": e, "s": s,
        "dq": dq, "Delta": Delta, "D_q": D_q, "W": W, "W0": W0,
        "Tslack": Tslack, "C1slack": C1slack, "C2slack": C2slack,
        "alpha": alpha, "Sigma": Sigma, "D_alpha": D_alpha, "H": H,
        "K": K, "J": J, "profile_ok": profile_ok,
    }


def ideal_slack(sd, B):
    """C3 slack for E=B+S (B minimal S-ideal generators, E subset S in witnesses)."""
    m = sd["m"]; w = sd["w"]; F = sd["F"]; c = sd["c"]
    e = sd["e"]; Lc = len(sd["L"]); W = sd["W"]
    # minimality of B
    for x in B:
        assert x >= 0 and x >= w[x % m]
    for i in range(len(B)):
        for j in range(len(B)):
            if i != j:
                assert not (B[i] - B[j] >= 0 and B[i] - B[j] >= w[(B[i] - B[j]) % m])
    er = [None] * m
    for x in B:
        for r in range(m):
            v = x + w[r]
            rr = v % m
            if er[rr] is None or v < er[rr]:
                er[rr] = v
    assert all(v is not None for v in er)
    # D = S \ E
    D = []
    for r in range(m):
        base = w[r]
        assert er[r] >= base  # E subset S
        cnt = (er[r] - base) // m
        for t in range(cnt):
            D.append(base + t * m)
    delta = len(D)
    alpha = max(0, max(D) - F) if D else 0
    r = len(B)
    lhs = (e + r) * delta
    rhs = 2 * r * Lc + 2 * (e + r - 1) * alpha + 2 * W
    slack = rhs - lhs
    beta2 = (e + r) * delta - 2 * r * Lc - 2 * (e + r - 1) * alpha  # 2*beta_E
    assert slack == 2 * W - beta2
    return {
        "B": list(B), "r": r, "delta": delta, "alpha": alpha,
        "D": sorted(D), "lhs": lhs, "rhs": rhs, "slack": slack,
        "beta2": beta2,
    }


def minimal_ideal_generators_from_downset(sd, Dset):
    """For D subset L a downset, E=S\\D; return minimal S-generators B of E."""
    m = sd["m"]; w = sd["w"]; c = sd["c"]; P = sd["P"]

    def inE(x):
        if x < 0 or x >= c + m:
            return False
        if x >= c:
            return True
        return x >= w[x % m] and x not in Dset

    B = []
    for x in range(0, c + m):
        if not inE(x):
            continue
        if x == 0:
            B.append(0)
            continue
        if not any(x - p >= 0 and inE(x - p) for p in P):
            B.append(x)
    return B


def enumerate_downsets_in_L(sd):
    L = sd["L"]
    rest = L[1:]
    inS = lambda x: x >= 0 and x >= sd["w"][x % sd["m"]]
    out = []
    for mask in range(1 << len(rest)):
        D = {0}
        for i, x in enumerate(rest):
            if (mask >> i) & 1:
                D.add(x)
        ok = True
        for x in D:
            for y in L:
                if 0 < y <= x and inS(x - y) and (x - y) not in D:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            out.append(D)
    return out


def enumerate_threshold_ideals(sd, K):
    """All proper S-ideals E subset S with thresholds t_r=w_r+m*k_r, 0<=k_r<=K.

    Returns list (ks, B, ideal_slack dict).  Closure is t_{r+j} <= t_r+w_j.
    """
    m = sd["m"]; w = sd["w"]; inS = lambda x: x >= 0 and x >= w[x % m]
    C = [[(w[r] + w[j] - w[(r + j) % m]) // m for j in range(m)] for r in range(m)]
    out = []
    for ks in product(range(K + 1), repeat=m):
        if all(x == 0 for x in ks):
            continue  # E=S, not proper
        ok = True
        for r in range(m):
            for j in range(m):
                if ks[(r + j) % m] > ks[r] + C[r][j]:
                    ok = False
                    break
            if not ok:
                break
        if not ok:
            continue
        t = [w[r] + m * ks[r] for r in range(m)]
        B = []
        for r in range(m):
            x = t[r]
            if x < 0:
                continue
            minimal = True
            for s in range(1, x + 1):
                if inS(s):
                    y = x - s
                    if y >= t[y % m]:
                        minimal = False
                        break
            if minimal:
                B.append(x)
        sl = ideal_slack(sd, B)
        out.append((list(ks), B, sl))
    return out


def main(write=False):
    # ------------------------------------------------------------------
    # Exact Kunz box: m=2..8, all k_i in [1,5].
    # ------------------------------------------------------------------
    box = {
        "m_min": 2, "m_max": 8, "max_k": 5,
        "total_valid_kunz": 0, "q_ge_2": 0, "q_ge_4": 0,
        "min_Tslack": None, "min_C1slack": None,
        "min_C2slack_q_ge_4": None, "min_C2slack_all_q_ge_2": None,
        "H_sign_counts": {"neg": 0, "zero": 0, "pos": 0},
        "J_sign_counts": {"neg": 0, "zero": 0, "pos": 0},
        "T_equality_witnesses": [],
        "T_violations": 0, "C1_violations": 0, "C2_violations_q_ge_4": 0,
        "implication_checks": 0,
    }

    for m in range(2, 9):
        for tup in product(range(1, 6), repeat=m - 1):
            if not kunz_valid(tup, m):
                continue
            sd = semigroup_data(m, list(tup))
            box["total_valid_kunz"] += 1
            if sd["q"] >= 2:
                box["q_ge_2"] += 1
            else:
                continue
            T = sd["Tslack"]; C1 = sd["C1slack"]; C2 = sd["C2slack"]
            box["min_Tslack"] = T if box["min_Tslack"] is None else min(box["min_Tslack"], T)
            box["min_C1slack"] = C1 if box["min_C1slack"] is None else min(box["min_C1slack"], C1)
            box["min_C2slack_all_q_ge_2"] = C2 if box["min_C2slack_all_q_ge_2"] is None else min(box["min_C2slack_all_q_ge_2"], C2)
            if sd["q"] >= 4:
                box["q_ge_4"] += 1
                box["min_C2slack_q_ge_4"] = C2 if box["min_C2slack_q_ge_4"] is None else min(box["min_C2slack_q_ge_4"], C2)
                if C2 < 0:
                    box["C2_violations_q_ge_4"] += 1
            if T < 0:
                box["T_violations"] += 1
            if C1 < 0:
                box["C1_violations"] += 1
            if T == 0 and len(box["T_equality_witnesses"]) < 100:
                box["T_equality_witnesses"].append({
                    "m": m, "k": list(tup), "q": sd["q"], "rho": sd["rho"],
                    "n": sd["n"], "p": sd["p"], "e": sd["e"], "|L|": len(sd["L"])
                })
            H = sd["H"]
            box["H_sign_counts"]["neg" if H < 0 else ("pos" if H > 0 else "zero")] += 1
            J = sd["J"]
            box["J_sign_counts"]["neg" if J < 0 else ("pos" if J > 0 else "zero")] += 1

            # Algebraic implication checks on every row.
            # T => C1 (using D_q >= 1; D_q=0 structural case checked separately below)
            if T >= 0 and sd["D_q"] >= 1:
                assert C1 >= 0
            # D_q = 0 forces s=0
            if sd["D_q"] == 0:
                assert sd["s"] == 0
            # C1 => T when K <= 0
            if C1 >= 0 and sd["K"] <= 0:
                assert T >= 0
            # C2 => T when H >= 0
            if C2 >= 0 and H >= 0:
                assert T >= 0
            # T => C2 when H <= 0
            if T >= 0 and H <= 0:
                assert C2 >= 0
            # C2 => C1 when e >= q
            if C2 >= 0 and sd["e"] >= sd["q"]:
                assert C1 >= 0
            # C1 => C2 when (q-e)Sigma >= (e-1)rho
            if C1 >= 0 and (sd["q"] - sd["e"]) * sd["Sigma"] >= (sd["e"] - 1) * sd["rho"]:
                assert C2 >= 0
            box["implication_checks"] += 1

        # End full box

    assert box["T_violations"] == 0
    assert box["C1_violations"] == 0
    assert box["C2_violations_q_ge_4"] == 0

    # ------------------------------------------------------------------
    # Exact scalar comparison witnesses for C3.
    # ------------------------------------------------------------------
    # W1: m=4,k=(4,2,2).  Target requires W>=tau=1, while every alpha=0
    # in-S ideal (D subset L) has beta_E <= 0.
    w1 = semigroup_data(4, [4, 2, 2])
    t1 = w1["p"] * (len(w1["L"]) - w1["q"] - 1)
    assert t1 == 1 and w1["W"] == 10 and w1["Tslack"] == 9
    ds1 = enumerate_downsets_in_L(w1)
    max_beta2_alpha0 = None
    for D in ds1:
        B = minimal_ideal_generators_from_downset(w1, D)
        if not B:
            continue
        sl = ideal_slack(w1, B)
        assert sl["alpha"] == 0
        if max_beta2_alpha0 is None or sl["beta2"] > max_beta2_alpha0:
            max_beta2_alpha0 = sl["beta2"]
    assert max_beta2_alpha0 == 0
    # Stronger: enumerate all in-S ideals with threshold indices k_r <= 8.
    th1 = enumerate_threshold_ideals(w1, 8)
    max_beta2_1 = None
    max_beta2_1_data = None
    for ks, B, sl in th1:
        if max_beta2_1 is None or sl["beta2"] > max_beta2_1:
            max_beta2_1 = sl["beta2"]
            max_beta2_1_data = {"ks": ks, "B": B, "delta": sl["delta"], "alpha": sl["alpha"],
                                "beta2": sl["beta2"], "slack": sl["slack"]}
    assert max_beta2_1 == 0
     # If some k_r >= 9, maxD >= min_r w_r + 8*m = 0+32=32, hence alpha>=19.
    # Using delta <= |L|+alpha and e=4, r>=1: 2*beta <= (e-r)|L|-(e+r-2)alpha <= 18-3*19 < 0.
    min_w = min(w1["w"])
    tail_alpha_lb = min_w + 8 * w1["m"] - w1["F"]
    assert tail_alpha_lb == 19
    assert (w1["e"] - 1) * len(w1["L"]) - (w1["e"] + 1 - 2) * tail_alpha_lb < 0
    w1_cert = {
        "source": "m=4, Kunz k=(4,2,2)",
        "m": 4, "k": [4, 2, 2], "w": w1["w"], "c": w1["c"], "q": w1["q"], "rho": w1["rho"],
        "n": w1["n"], "p": w1["p"], "e": w1["e"], "s": w1["s"], "|L|": len(w1["L"]),
        "W": w1["W"], "W0": w1["W0"], "Tslack": w1["Tslack"], "tau": t1,
        "number_of_L_downsets_checked": len(ds1),
        "max_beta2_alpha0": max_beta2_alpha0,
        "threshold_K": 8,
        "number_of_in_S_ideals_checked": len(th1),
        "max_beta2_all_in_S_ideals": max_beta2_1,
        "max_beta2_data": max_beta2_1_data,
        "tail_bound": {"min_w_all": min_w, "alpha_lower_bound_if_k_ge_9": tail_alpha_lb,
                       "2beta_upper_bound": (w1["e"] - 1) * len(w1["L"]) - (w1["e"] - 1) * tail_alpha_lb},
        "note": "for every proper E subset S one has 2*beta_E <= 0 (exhaustive k_r<=8 plus tail bound), while 2*tau=2; hence the C3 scalar bounds for E subset S do not imply W>=tau=1",
    }

    # W2: m=6,k=(4,2,2,2,2), ideal B={6,25}, E=B+S.
    # beta_E=4 > tau=3, so target's scalar W>=3 does not imply this C3 inequality.
    w2 = semigroup_data(6, [4, 2, 2, 2, 2])
    t2 = w2["p"] * (len(w2["L"]) - w2["q"] - 1)
    assert t2 == 3 and w2["W"] == 28 and w2["Tslack"] == 25
    sl2 = ideal_slack(w2, [6, 25])
    assert sl2["beta2"] == 8 and sl2["slack"] == 48 and sl2["r"] == 2 and sl2["delta"] == 5
    w2_cert = {
        "source": "m=6, Kunz k=(4,2,2,2,2), B=[6,25]",
        "m": 6, "k": [4, 2, 2, 2, 2], "w": w2["w"], "c": w2["c"], "F": w2["F"],
        "q": w2["q"], "rho": w2["rho"], "n": w2["n"], "p": w2["p"], "e": w2["e"],
        "|L|": len(w2["L"]), "W": w2["W"], "W0": w2["W0"], "Tslack": w2["Tslack"],
        "tau": t2, "ideal": sl2,
        "note": "2*beta=8 > 2*tau=6; C3(E) requires W>=4 while T gives only W>=3 as a scalar bound",
    }

    # Known near-miss witnesses from the problem statement (checks T slack > 0).
    near = []
    for name, m, k in [
        ("<14,22,23> U [56,inf)", 14, [4, 3, 3, 3, 4, 4, 4, 1, 1, 4, 4, 4, 4]),
        ("<19,26,27> U [90,inf)", 19, [5, 4, 4, 4, 4, 5, 1, 1, 5, 5, 5, 5, 5, 2, 2, 2, 4, 4]),
    ]:
        assert kunz_valid(k, m)
        sd = semigroup_data(m, k)
        near.append({
            "name": name, "m": m, "k": k, "c": sd["c"], "q": sd["q"], "rho": sd["rho"],
            "n": sd["n"], "p": sd["p"], "e": sd["e"], "|L|": len(sd["L"]),
            "W0": sd["W0"], "W": sd["W"], "Tslack": sd["Tslack"],
            "C1slack": sd["C1slack"], "C2slack": sd["C2slack"], "H": sd["H"], "K": sd["K"],
        })
        assert sd["Tslack"] >= 0

    cert = {
        "schema": "m8_d5_exact_certificate_v1",
        "arithmetic": "exact Python integers only; no floating point",
        "box": box,
        "witnesses": {"C3_scalar_insufficiency_W1": w1_cert,
                       "C3_scalar_excess_W2": w2_cert,
                       "known_near_misses": near},
        "all_checks_passed": True,
    }

    if write:
        with open(CERT_PATH, "w") as f:
            json.dump(cert, f, indent=2, sort_keys=True)
            f.write("\n")
        print("wrote", CERT_PATH)
    else:
        with open(CERT_PATH) as f:
            saved = json.load(f)
        assert saved == cert, "certificate.json does not match recomputation"
        print("certificate.json matches exact recomputation")

    print(json.dumps(box, indent=2, sort_keys=True))
    print("C3 W1 max_beta2_all_in_S =", max_beta2_1, "tau =", t1, "in_S_ideals =", len(th1))
    print("C3 W2 beta2 =", sl2["beta2"], "tau*2 =", 2 * t2, "slack =", sl2["slack"])
    print("ALL EXACT CHECKS PASSED")


if __name__ == "__main__":
    main(write="--write" in sys.argv)

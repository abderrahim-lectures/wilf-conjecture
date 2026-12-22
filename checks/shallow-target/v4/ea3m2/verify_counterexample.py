#!/usr/bin/env python3
"""Exact standalone verifier for the refutation of conj_q4_criterion_C.

For the completion-profile criterion (C):
    q*alpha_q <= e*D_prof + q*(n-1) + rho,
with D_prof = sum_{i=1}^{q-2} (q-1-i)*alpha_i, we verify two semigroups
built from the optimal 2-basis A = {1,3,4,9,11,16,21,23,28,29,31,32}:
  m = 64: (C) holds with equality (slack 0);
  m = 65: (C) fails (slack -4).
The semigroups are given by their Kunz vectors k_r = 2 (r in A), 4 otherwise.
All arithmetic is exact integer arithmetic; no floating point is used.
"""
import json

A = [1, 3, 4, 9, 11, 16, 21, 23, 28, 29, 31, 32]
Aset = set(A)

def analyse(m):
    # 1. Exact coverage check for the 2-basis: every x in [1,m-1] outside A
    #    must be a sum of two (not necessarily distinct) elements of A.
    covered = set(A)
    for a in A:
        for b in A:
            covered.add(a + b)
    missing = [x for x in range(1, m) if x not in covered]
    assert not missing, (m, "not a 2-basis of [1,m-1]", missing[:10])
    assert (m - 1) not in Aset, (m, "m-1 must not be in A")

    # 2. Kunz vector and exact Kunz-validity check (1 <= i <= j <= m-1).
    k = [0] * m
    for r in range(1, m):
        k[r] = 2 if r in Aset else 4
    for i in range(1, m):
        for j in range(i, m):
            s = i + j
            if s < m:
                assert k[i] + k[j] >= k[s], (m, i, j, "kunz below")
            elif s > m:
                assert k[i] + k[j] + 1 >= k[s - m], (m, i, j, "kunz above")

    # 3. Apery set w_r = r + m*k_r; conductor, q, rho.
    w = [0] * m
    for r in range(1, m):
        w[r] = r + m * k[r]
    maxw = max(w)
    c = maxw - m + 1
    q = (c + m - 1) // m
    rho = q * m - c
    assert q == 4 and rho == 0 and c == 4 * m, (m, q, rho, c)

    # 4. True decomposability: w_r = w_a + w_b with a,b >= 1.
    pos = {w[r]: r for r in range(1, m)}
    dec = set()
    for a in range(1, m):
        for b in range(a, m):
            s = w[a] + w[b]
            if s > maxw:
                continue
            if s in pos:
                dec.add(pos[s])

    # 5. Apery profile and invariants.
    alpha = [0] * (q + 1)
    alpha[0] = 1
    e = 1               # m itself
    p_q = 0
    n = 1               # m is a primitive generator below c
    for r in range(1, m):
        lev = (w[r] + rho) // m
        is_primitive = (r not in dec)
        if is_primitive:
            e += 1
            if w[r] < c:
                n += 1
            else:
                p_q += 1
        if 1 <= lev <= q - 1:
            alpha[lev] += 1
        elif lev == q and not is_primitive:
            alpha[q] += 1
    Sigma = sum(alpha[1:q])
    D_prof = sum((q - 1 - i) * alpha[i] for i in range(1, q - 1))
    genus = sum(k[1:])
    ell = c - genus
    W = e * ell - c
    W0 = n * ell - q * (1 + Sigma + alpha[q]) + rho
    s_dec = m - e
    Dq = sum(q - k[r] for r in range(1, m))
    # Exact identities
    assert ell == q + Sigma + D_prof, (m, ell, q, Sigma, D_prof)
    assert m == 1 + Sigma + alpha[q] + p_q, (m, Sigma, alpha[q], p_q)
    assert e == n + p_q
    assert s_dec == 1 + Sigma + alpha[q] - n
    assert W == e * D_prof + q * (n - 1 - alpha[q]) + (e - q) * Sigma + rho
    assert W == W0 + p_q * (ell - q)
    assert Dq == ell - q + rho
    assert W == e * Dq - s_dec * q - (e - 1) * rho

    # 6. Independent reconstruction from candidate minimal generators.
    # Candidates: m and all nonzero indecomposable Apery elements.
    P_cand = [m] + sorted(w[r] for r in range(1, m) if r not in dec)
    BOUND = 6 * m
    reachable = [False] * (BOUND + 1)
    reachable[0] = True
    for x in range(BOUND + 1):
        if reachable[x]:
            for g in P_cand:
                if x + g <= BOUND:
                    reachable[x + g] = True
    c2 = 0
    for x in range(BOUND, -1, -1):
        if not reachable[x]:
            c2 = x + 1
            break
    assert c2 == c, (m, "generator closure conductor", c2, c)
    assert all(reachable[x] for x in range(c, BOUND + 1)), (m, "tail")
    ell2 = sum(1 for x in range(c) if reachable[x])
    assert ell2 == ell, (m, "closure |L|", ell2, ell)
    Sset = {x for x in range(BOUND + 1) if reachable[x]}
    # Apéry set of the reconstructed monoid must equal w exactly.
    for r in range(m):
        least = min(x for x in Sset if x % m == r)
        assert least == w[r], (m, "Apery mismatch", r, least, w[r])
    for g in P_cand:
        assert not any(a > 0 and a in Sset and (g - a) in Sset
                       for a in range(1, g)), (m, "candidate generator decomposable", g)
    for x in sorted(Sset):
        if x == 0 or x > c + m - 1 or x in P_cand:
            continue
        assert any(a > 0 and a in Sset and (x - a) in Sset
                   for a in range(1, x)), (m, "element not generated", x)

    # 7. Criterion (C) and strengthenings.
    C_lhs = q * alpha[q]
    C_rhs = e * D_prof + q * (n - 1) + rho
    C_slack = C_rhs - C_lhs
    Cprime_diff = alpha[q] - (D_prof + n - 1 + rho // q)
    C0_diff = q * (ell - q) + rho - q * s_dec
    B_slack = e * Dq - s_dec * q
    E_slack = W0 + p_q
    completion_slack = ell * W0 - (ell - q) * (n * ell - c)
    assert B_slack == W + (e - 1) * rho
    assert E_slack == W - p_q * (ell - q - 1)
    assert completion_slack == q * W
    return {
        "m": m, "A": A, "k": k, "q": q, "rho": rho, "c": c, "ell": ell,
        "e": e, "n": n, "p_q": p_q, "s": s_dec,
        "alpha": alpha, "Sigma": Sigma, "D_prof": D_prof, "D_q": Dq,
        "W": W, "W0": W0, "P_minimal_generators": P_cand,
        "criterion_C_lhs": C_lhs, "criterion_C_rhs": C_rhs,
        "criterion_C_slack": C_slack,
        "slack_equals_W_minus_(e-q)Sigma": W - (e - q) * Sigma,
        "Cprime_diff": Cprime_diff, "C0_rhs_minus_lhs": C0_diff,
        "node1_B_slack": B_slack, "target_E_slack": E_slack,
        "completion_surplus_equals_qW": completion_slack,
    }

res64 = analyse(64)
res65 = analyse(65)
assert res64["criterion_C_slack"] == 0, res64["criterion_C_slack"]
assert res65["criterion_C_slack"] == -4, res65["criterion_C_slack"]
assert res65["criterion_C_lhs"] > res65["criterion_C_rhs"]
assert res65["slack_equals_W_minus_(e-q)Sigma"] == -4
assert res65["Cprime_diff"] > 0 and res65["C0_rhs_minus_lhs"] < 0

print(json.dumps({"m64_sharp_equality": res64, "m65_refutation": res65}, indent=2))
print("VERIFIED: at m=65, q*alpha_q=%d > %d=e*D_prof+q*(n-1)+rho (slack %d); at m=64 equality slack=0."
      % (res65["criterion_C_lhs"], res65["criterion_C_rhs"], res65["criterion_C_slack"]))

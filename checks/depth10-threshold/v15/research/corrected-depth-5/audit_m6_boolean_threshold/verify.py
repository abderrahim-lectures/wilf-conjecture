#!/usr/bin/env python3
"""
Exact verifier for PROOF.md:
  "The fixed-n threshold of the Boolean truncation defect"
Direction G, swarm smxz9sn7u, member m6.

All assertions use Python integers / exact integer cross-multiplication only.
No floating point anywhere.  Direct brute-force verification is performed for
5 <= n <= 40, T <= q <= T+6.

Run:  python3 verify.py
Writes certificate.json and prints its SHA-256.
"""

from math import comb
from fractions import Fraction
import hashlib
import json
import sys
import time

# ----------------------------------------------------------------------
# Definitions copied literally from the project statement
# ----------------------------------------------------------------------

def B_k(q, n, k):
    return (q - k) * (n * n - comb(n + k - 1, k))

def B(q, n):
    return min(B_k(q, n, k) for k in range(1, q + 1))

def Phi(q, n):
    return n * n - comb(n + q - 2, q - 1)

def Delta(q, n):
    return Phi(q, n) - B(q, n)

def Slack(q, n):
    return Delta(q, n) - Delta(q - 1, n)

def F_k(q, n, k):
    return (q * comb(n + k - 2, k)
            - (n - 1) * comb(n + k - 2, k - 1)
            - comb(n + q - 3, q - 1))

def maxF(q, n):
    return max(F_k(q, n, k) for k in range(2, q + 1))

def M_noB(q, n):
    return -(n - 1) * n - comb(n + q - 3, q - 1)

def direct_hold(q, n):
    """(BT) from the definition, including M_noB."""
    lhs = max(maxF(q, n), M_noB(q, n))
    rhs = Slack(q, n)
    return lhs <= rhs, lhs, rhs

# ----------------------------------------------------------------------
# Auxiliary exact quantities used in PROOF.md
# ----------------------------------------------------------------------

def c_k(m, k):
    # c_k = C(k+m, m)
    return comb(k + m, m)

def d_k(m, k):
    # d_k = C(k+m-1, m-1)
    return comb(k + m - 1, m - 1)

def W_brute(m, Q):
    N = (m + 1) ** 2
    return max((Q - k) * (c_k(m, k) - N) for k in range(1, Q + 1))

def W_formula(m, Q):
    s0 = -(-Q // (m + 1))          # ceil(Q/(m+1))
    N = (m + 1) ** 2
    return s0 * (c_k(m, Q - s0) - N)

def M_brute(m, Q):
    return max((Q - k) * d_k(m, k) for k in range(2, Q + 1))

def M_formula(m, Q):
    r = -(-Q // m)                 # ceil(Q/m)
    return r * d_k(m, Q - r)

def A_s(m, Q, s):
    return s * d_k(m, Q - s)

# ----------------------------------------------------------------------
# Checks
# ----------------------------------------------------------------------

def main():
    t_start = time.time()
    log = []
    cert = {
        "problem": "Boolean truncation defect fixed-n threshold",
        "direction": "G",
        "swarm": "smxz9sn7u",
        "member": "m6",
        "theorem": "For n>=5, T=(n-1)(n-2): for q>=T, (BT) holds iff q=T, with equality at q=T, and fails for all q>T.",
        "checks": {},
        "threshold_table": [],
    }
    n_cells = 0

    # ---- [1] Algebraic identities underlying (0.1)-(0.2) -------------
    ident_cells = 0
    for q in range(2, 61):
        for n in range(2, q + 6):
            m = n - 1
            if m < 1:
                continue
            C = comb(n + q - 3, q - 1)
            # F(q,q) = -C, M_noB < F(q,q)
            assert F_k(q, n, q) == -C
            assert M_noB(q, n) < F_k(q, n, q)
            # (n-1) C(n+k-2,k-1) = k C(n+k-2,k)
            for k in range(2, min(q, 8) + 1):
                assert (n - 1) * comb(n + k - 2, k - 1) == k * comb(n + k - 2, k)
                assert F_k(q, n, k) == (q - k) * d_k(m, k) - d_k(m, q - 1)
            # B_q = -W(q); Delta/Slack identities
            assert B(q, n) == -W_brute(m, q)
            if q >= 3:
                assert Slack(q, n) == W_brute(m, q) - W_brute(m, q - 1) - d_k(m, q - 1)
            assert maxF(q, n) == M_brute(m, q) - d_k(m, q - 1)
            ident_cells += 1
    cert["checks"]["algebraic_identities"] = {
        "q_range": [2, 60], "n_range": "2..q+5", "cells": ident_cells,
        "status": "PASS"
    }
    log.append(f"[1] algebraic identities (0.1)-(0.2), F_k etc.: {ident_cells} cells OK")

    # ---- [2] Lemma 1 (binomial lower bound) and its proof algebra ----
    lemma1_cells = 0
    for m in range(4, 121):
        t0 = (m - 1) ** 2
        for t in (t0, t0 + 1, t0 + 2):
            assert comb(t + m - 1, m) > (m + 1) ** 2 * t
            lemma1_cells += 1
    # base m=4, t=9 exact check and g(m) checks with exact Fractions
    assert 9 ** 3 > 25 * 24
    g5 = Fraction(25 ** 4, 16 * 36 * 120)
    assert g5 > 1
    for m in range(5, 80):
        # compare directly g(m) formula via factorial
        fac = 1
        for i in range(2, m + 1):
            fac *= i
        g = Fraction((m * m) ** (m - 1), 2 ** (m - 1) * (m + 1) ** 2 * fac)
        ratio = Fraction((m + 1) ** 3, 2 * (m + 2) ** 2) * Fraction((m + 1) ** (2 * m - 2), m ** (2 * m - 2))
        # exact identity g(m+1)/g(m) = ratio
        fac2 = fac * (m + 1)
        g_next = Fraction(((m + 1) ** 2) ** m, 2 ** m * (m + 2) ** 2 * fac2)
        assert g_next == g * ratio
        assert ratio > 1
        assert g > 1
    # also verify (m-1)^2 >= m^2/2 for m>=4 exactly
    for m in range(4, 200):
        assert 2 * (m - 1) ** 2 >= m * m
    cert["checks"]["lemma1_binomial_bound"] = {
        "m_range": [4, 120], "t_checked": "(m-1)^2,(m-1)^2+1,(m-1)^2+2",
        "cells": lemma1_cells, "g_ratio_range": [5, 79], "status": "PASS"
    }
    log.append(f"[2] Lemma 1 binomial bound: {lemma1_cells} direct cells + exact g(m) ratio checks OK")

    # ---- [3] Lemma 2 / Section 1: maximiser formulas ------------------
    max_cells = 0
    for m in range(4, 26):
        T = m * (m - 1)
        for Q in range(T - 2, T + 7):
            assert W_brute(m, Q) == W_formula(m, Q), (m, Q)
            assert M_brute(m, Q) == M_formula(m, Q), (m, Q)
            # tie structure when m | Q
            r = -(-Q // m)
            if Q % m == 0:
                assert A_s(m, Q, r + 1) == A_s(m, Q, r)
            max_cells += 1
    cert["checks"]["maximiser_lemmas"] = {
        "m_range": [4, 25], "Q_range": "T-2..T+6", "cells": max_cells,
        "status": "PASS"
    }
    log.append(f"[3] maximiser formulas for M and W (Lemmas 1-2): {max_cells} cells OK")

    # ---- [4] Direct brute-force verification of the theorem ----------
    # n=5..25, q=T..T+6 from the literal definitions (no use of lemmas)
    brute_cells = 0
    brute_max_n = 40
    brute_qmax_offset = 6
    for n in range(5, brute_max_n + 1):
        m = n - 1
        T = (n - 1) * (n - 2)
        assert T == m * (m - 1)
        for q in range(T, T + brute_qmax_offset + 1):
            h, lhs, rhs = direct_hold(q, n)
            if q == T:
                assert h, (n, q, lhs, rhs)
                assert lhs == rhs, (n, q, lhs, rhs)
                # closed-form value at T
                val = (n - 2) * comb(T, n - 2) - comb(T + n - 3, n - 2)
                assert lhs == val, (n, lhs, val)
                assert rhs == val
                # M_noB is strictly below F(q,q) <= maxF
                assert M_noB(q, n) < F_k(q, n, q) <= maxF(q, n)
            else:
                assert not h, (n, q, lhs, rhs)
                gap = lhs - rhs
                assert gap > 0
                # gap formula at T+1, T+2, T+3
                if q - T <= 3:
                    gform = (n - 1) * comb(q - 1, n - 2) - (n - 2) * comb(q, n - 2)
                    assert gap == gform, (n, q, gap, gform)
                    assert gform > 0
                # gap formula in terms of A_r-A_s0 or n^2 bound
                m = n - 1
                if q % (m + 1) == 1:
                    assert gap >= n * n, (n, q, gap)
                else:
                    s0 = -(-q // (m + 1))
                    r = -(-q // m)
                    assert gap == A_s(m, q, r) - A_s(m, q, s0), (n, q, gap)
            brute_cells += 1
    cert["checks"]["direct_theorem_bruteforce"] = {
        "n_range": [5, brute_max_n],
        "q_range": "T..T+%d" % brute_qmax_offset,
        "cells": brute_cells, "status": "PASS"
    }
    log.append(f"[4] direct brute-force theorem check n=5..{brute_max_n}, q=T..T+{brute_qmax_offset}: {brute_cells} cells OK")

    # ---- [5] Original observed threshold n=5..20, q=T..T+3 -----------
    obs_cells = 0
    for n in range(5, 21):
        T = (n - 1) * (n - 2)
        for q in range(T, T + 4):
            h, lhs, rhs = direct_hold(q, n)
            if q == T:
                assert h and lhs == rhs
            else:
                assert (not h) and lhs > rhs
            obs_cells += 1
    cert["checks"]["observed_threshold_n5_20"] = {
        "cells": obs_cells, "status": "PASS"
    }
    log.append(f"[5] original observed threshold pattern n=5..20, q=T..T+3: {obs_cells} cells OK")

    # ---- [5b] Long-range direct check n=5..15, q=T..200 ---------------
    long_cells = 0
    for n in range(5, 16):
        T = (n - 1) * (n - 2)
        for q in range(T, 201):
            h, lhs, rhs = direct_hold(q, n)
            assert h == (q == T), (n, q, h)
            if q == T:
                assert lhs == rhs
            else:
                assert lhs > rhs
            long_cells += 1
    cert["checks"]["long_range_direct_n5_15_q_to_200"] = {
        "n_range": [5, 15], "q_range": "T..200", "cells": long_cells,
        "status": "PASS"
    }
    log.append(f"[5b] long-range direct check n=5..15, q=T..200: {long_cells} cells OK")

    # ---- [6] Certificate table ---------------------------------------
    for n in range(5, 21):
        m = n - 1
        T = m * (m - 1)
        h, lhs, rhs = direct_hold(T, n)
        assert h and lhs == rhs
        row = {
            "n": n, "T": T,
            "value_at_T": lhs,
            "gap_T1": direct_hold(T + 1, n)[1] - direct_hold(T + 1, n)[2],
            "gap_T2": direct_hold(T + 2, n)[1] - direct_hold(T + 2, n)[2],
            "gap_T3": direct_hold(T + 3, n)[1] - direct_hold(T + 3, n)[2],
        }
        # closed forms
        assert row["value_at_T"] == (n - 2) * comb(T, n - 2) - comb(T + n - 3, n - 2)
        for r in (1, 2, 3):
            q = T + r
            gform = (n - 1) * comb(q - 1, n - 2) - (n - 2) * comb(q, n - 2)
            assert row[f"gap_T{r}"] == gform > 0
        cert["threshold_table"].append(row)

    # ---- [7] Final summary -------------------------------------------
    cert["counts"] = {
        "algebraic_identity_cells": ident_cells,
        "lemma1_cells": lemma1_cells,
        "maximiser_cells": max_cells,
        "bruteforce_theorem_cells": brute_cells,
        "observed_threshold_cells": obs_cells,
        "long_range_direct_cells": long_cells,
        "total_cells": ident_cells + lemma1_cells + max_cells + brute_cells + obs_cells + long_cells,
    }
    cert["status"] = "ALL CHECKS PASSED"
    cert["elapsed_seconds_integer_note"] = "verifier uses exact int/Fraction only; elapsed is not part of any assertion"

    payload = json.dumps(cert, sort_keys=True, indent=2) + "\n"
    with open("certificate.json", "w") as f:
        f.write(payload)
    sha = hashlib.sha256(payload.encode("utf-8")).hexdigest()

    for line in log:
        print(line)
    print(f"[6] threshold table n=5..20 with exact closed forms: PASS")
    print(f"[7] certificate.json SHA-256 = {sha}")
    print("ALL CHECKS PASSED")
    print(f"elapsed {time.time() - t_start:.2f}s")
    return 0

if __name__ == "__main__":
    sys.exit(main())

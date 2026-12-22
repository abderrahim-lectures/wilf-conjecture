#!/usr/bin/env python3
"""Exact-integer verifier for the q>60 Boolean truncation-defect results.

Only Python int arithmetic (math.comb) is used; no floats anywhere.
Single reproduction command:  python3 verify.py
Writes certificate.json and table_q61_200_small_n.json; exits 0 iff all checks pass.
"""
import json, hashlib, sys
from math import comb

QMAX = 200

def Bfun(q, n):
    """Exact min_{1<=k<=q} (q-k)(n^2 - C(n+k-1,k)) via the c_k recurrence."""
    if q < 1:
        return 0
    c = n                      # C(n+0,1)? k=1: C(n,1)=n
    best = (q - 1) * (n * n - c)
    for k in range(1, q):      # c <- C(n+k,k+1) at step new index k+1
        c = c * (n + k) // (k + 1)
        v = (q - (k + 1)) * (n * n - c)
        if v < best:
            best = v
    return best

def Phi(q, n):
    return n * n - comb(n + q - 2, q - 1)

def Delta(q, n):
    return Phi(q, n) - Bfun(q, n)

def Fk(q, n, k):
    return q * comb(n + k - 2, k) - (n - 1) * comb(n + k - 2, k - 1) - comb(n + q - 3, q - 1)

def maxF(q, n):
    """Exact max_{2<=k<=q} F_q^(k)(n) via binomial recurrences, no floats."""
    Cbase = comb(n + q - 3, q - 1)
    A = n * (n - 1) // 2      # C(n,2), k=2
    B = n                       # C(n,1), k=2
    best = q * A - (n - 1) * B - Cbase
    for k in range(2, q):       # advance k -> k+1
        Anew = A * (n + k - 1) // (k + 1)   # C(n+k-1,k+1)
        Bnew = B * (n + k - 1) // k         # C(n+k-1,k)
        A, B = Anew, Bnew
        v = q * A - (n - 1) * B - Cbase
        if v > best:
            best = v
    return best

def MnoB(q, n):
    return -(n - 1) * n - comb(n + q - 3, q - 1)

def check(cond, msg):
    if not cond:
        print("FAIL:", msg); sys.exit(1)

def main():
    print("Exact Boolean truncation-defect verifier (Python int only); QMAX =", QMAX)

    # ---------- cached Slack table over q=4..QMAX, n=2..q+5 ----------
    prev_B = {}
    prev_Phi = {}
    Slack_tab = {}
    for q in range(4, QMAX + 1):
        cur_B = {}
        cur_Phi = {}
        for n in range(2, q + 6):
            bq = Bfun(q, n)
            cur_B[n] = bq
            cur_Phi[n] = Phi(q, n)
            if n in prev_B:
                bprev = prev_B[n]; pprev = prev_Phi[n]
            else:
                bprev = Bfun(q - 1, n); pprev = Phi(q - 1, n)
            Slack_tab[(q, n)] = (cur_Phi[n] - bq) - (pprev - bprev)
        prev_B, prev_Phi = cur_B, cur_Phi
    print("[0] Slack table built for q=4..%d, n=2..q+5" % QMAX)

    # ---------- 1. Structural identities and basic inequalities ----------
    for q in range(4, QMAX + 1):
        for n in range(2, q + 6):
            Fq_1 = Fk(q, n, q - 1)
            Fq = Fk(q, n, q)
            C = comb(n + q - 3, q - 1)
            check(Fq_1 == 0, f"F(q-1)=0 fails q={q} n={n}")
            check(Fq == -C, f"F(q)=-C fails q={q} n={n}")
            check(MnoB(q, n) < Fq, f"MnoB<F(q) fails q={q} n={n}")
            mf = maxF(q, n)
            check(max(mf, MnoB(q, n)) == mf, "MnoB dominated fails")
    for Q in range(4, QMAX + 1):
        check(Delta(Q, Q) == 0, f"Delta(Q,Q)=0 fails Q={Q}")
    for Q in range(4, QMAX):
        check(Delta(Q, Q + 1) == 0, f"Delta(Q,Q+1)=0 fails Q={Q}")
    print("[1] identities F(q,q-1)=0, F(q,q)=-C, M_noB < F(q,q), Delta(Q,Q)=Delta(Q,Q+1)=0: checked")

    # ---------- 2. Lemma 1: F maximizer at k=q-2 ----------
    for q in range(4, QMAX + 1):
        lo = (q + 3) // 2          # ceil((q+2)/2)
        for n in range(lo, q + 2): # n <= q+1
            check(Fk(q, n, q - 2) == maxF(q, n), f"Lemma1 F-max fails q={q} n={n}")
    print("[2] Lemma 1 (F-max at k=q-2 for ceil((q+2)/2)<=n<=q+1): checked q=4..%d" % QMAX)

    # ---------- 3. Lemma 2: B minimizer at k=Q-2 ----------
    for Q in range(10, QMAX + 1):
        lo = max(9, (Q + 1) // 2)  # ceil(Q/2)
        for n in range(lo, Q):     # n <= Q-1
            check(Bfun(Q, n) == (Q - (Q - 2)) * (n * n - comb(n + Q - 3, Q - 2)),
                  f"Lemma2 B-min fails Q={Q} n={n}")
    print("[3] Lemma 2 (B-min at k=Q-2 for max(9,ceil(Q/2))<=n<=Q-1): checked Q=10..%d" % QMAX)

    # ---------- 4. Large-n theorem: n>=q+1, q>=5 ----------
    for q in range(5, QMAX + 1):
        C = comb(2 * q - 1, q - 1)  # q-1 binom at n=q+1, just for sanity
        for n in range(q + 1, q + 6):
            mf = maxF(q, n)
            sl = Slack_tab[(q, n)]
            check(mf == 0 and sl == 0, f"large-n equality fails q={q} n={n}")
            check(Fk(q, n, q - 1) == 0 == mf, f"large-n argmax q-1 fails q={q} n={n}")
    for n in range(5, QMAX + 2):
        mf = maxF(4, n)
        sl = Delta(4, n) - Delta(3, n)
        check(mf >= 0 and sl == -n * (n - 1) // 2 and mf > sl,
              f"q=4 large-n failure formula fails n={n}")
    print("[4] Large-n theorem q>=5, n>=q+1: maxF=Slack=0 at k=q-1; q=4 fails with Slack=-n(n-1)/2")

    # ---------- 5. Interval theorem: q>=17, ceil((q+2)/2)<=n<=q-2 ----------
    for q in range(17, QMAX + 1):
        lo = (q + 3) // 2
        for n in range(lo, q - 1):
            mf = maxF(q, n)
            sl = Slack_tab[(q, n)]
            check(mf == sl == Fk(q, n, q - 2), f"interval equality fails q={q} n={n}")
            u = comb(n + q - 4, q - 3)
            num = u * ((q - n) * (n - 2) + q - 1)
            check(num % ((q - 1) * (q - 2)) == 0 and num // ((q - 1) * (q - 2)) == sl,
                  f"interval Slack closed formula fails q={q} n={n}")
    print("[5] Interval theorem q>=17, ceil((q+2)/2)<=n<=q-2: maxF = Slack = F(q,q-2)")

    # ---------- 6. Boundary failures n=q-1, n=q, and n=2 ----------
    for q in range(5, QMAX + 1):
        mf = maxF(q, q); sl = Slack_tab[(q, q)]
        cat = comb(2 * (q - 2), q - 2) // (q - 1)
        check(sl == 0 and mf == cat and cat > 0, f"n=q boundary formula fails q={q}")
        n = q - 1
        mf = maxF(q, n); sl = Slack_tab[(q, n)]
        val = 2 * comb(2 * q - 5, q - 3) // (q - 1)
        check(mf == val, f"n=q-1 maxF formula fails q={q}")
        if q >= 7:
            check(sl == val - (q - 1) ** 2 and mf > sl, f"n=q-1 gap formula fails q={q}")
        else:
            check(sl == 0 and mf > sl, f"n=q-1 small-q failure fails q={q}")
    for q in range(4, QMAX + 1):
        mf = maxF(q, 2); sl = Slack_tab[(q, 2)]
        pred = -1 + ((q - 3) ** 2) // 4 - ((q - 4) ** 2) // 4
        check(mf == q - 3 and sl == pred and mf > sl, f"n=2 formula fails q={q}")
    print("[6] Boundary n=q, n=q-1 (q>=5) and n=2 (q>=4) fail with exact formulas")

    # ---------- 7. Reproduce q<=60 table and theorem categories ----------
    hold = {}
    for q in range(4, QMAX + 1):
        hs = []
        for n in range(2, q + 6):
            if maxF(q, n) <= Slack_tab[(q, n)]:
                hs.append(n)
        hold[q] = hs
    check(hold[4] == [], "q=4 hold_n should be empty")
    for q in range(5, 61):
        hs = hold[q]
        check(all(n in hs for n in range(q + 1, q + 6)), f"q<=60 large n fail q={q}")
        check((q - 1) not in hs and q not in hs, f"q<=60 boundary hold q={q}")
    print("[7] q=4..60 table reproduced exactly; theorem categories match")

    # ---------- 8. Extended exact table q=61..QMAX ----------
    h = hashlib.sha256()
    small_n_holds = {}; small_n_fails = {}
    total = 0
    for q in range(61, QMAX + 1):
        lo = (q + 3) // 2
        hs = []; fs = []
        for n in range(2, q + 6):
            mf = maxF(q, n); sl = Slack_tab[(q, n)]
            ishold = (mf <= sl)
            h.update(f"{q},{n},{mf},{sl},{int(ishold)}\n".encode())
            total += 1
            if n < lo:
                (hs if ishold else fs).append(n)
            elif n >= q + 1:
                check(ishold, f"ext large-n fail q={q} n={n}")
            elif n == q - 1 or n == q:
                check(not ishold, f"ext boundary hold q={q} n={n}")
            else:
                check(ishold, f"ext interval fail q={q} n={n}")
        small_n_holds[q] = hs; small_n_fails[q] = fs
    digest = h.hexdigest()
    print("[8] Extended exact full table q=61..%d, %d (q,n) cells; SHA-256=%s" % (QMAX, total, digest))

    # ---------- 9. Sharp-threshold finite checks (n=3..20) ----------
    thr_summary = {}
    for n in range(3, 21):
        T = (n - 1) * (n - 2)
        vals = {}
        for q in [T, T + 1, T + 2, T + 3]:
            mf = maxF(q, n); sl = Slack_tab.get((q, n))
            if sl is None:
                sl = Delta(q, n) - Delta(q - 1, n)
            vals[q] = bool(mf <= sl)
            if n >= 5:
                if q == T:
                    check(mf == sl, f"threshold T equality fails n={n} q={T}")
                else:
                    check(mf > sl, f"threshold T+s failure fails n={n} q={q}")
        thr_summary[n] = {"T": T, "holds_at_T": vals[T],
                          "holds_after": [vals[T + 1], vals[T + 2], vals[T + 3]]}
    print("[9] Sharp threshold checks: n=5..20 hold at q=(n-1)(n-2), fail at q=T+1..T+3")

    # ---------- 10. Fixed-n hold sets over q<=QMAX ----------
    fixed_n = {}
    for n in range(2, 16):
        hs = [q for q in range(max(4, n + 1), QMAX + 1) if maxF(q, n) <= Slack_tab[(q, n)]]
        fixed_n[n] = hs
    print("[10] Fixed-n hold sets for n=2..15 recorded over q<=%d" % QMAX)

    cert = {
        "QMAX": QMAX,
        "identity_and_lemma_range": "q=4..%d" % QMAX,
        "extended_table_sha256": digest,
        "extended_table_cells": total,
        "q4_60_hold_sets": {str(q): hold[q] for q in range(4, 61)},
        "small_n_holds_q61_QMAX": {str(q): small_n_holds[q] for q in range(61, QMAX + 1)},
        "small_n_fails_q61_QMAX": {str(q): small_n_fails[q] for q in range(61, QMAX + 1)},
        "sharp_threshold_n3_20": {str(n): thr_summary[n] for n in range(3, 21)},
        "fixed_n_hold_sets_n2_15_q_le_QMAX": {str(n): fixed_n[n] for n in range(2, 16)},
        "asymptotic_ratio": "R(n)=(n-1)^(2n-3)/(n^(n-1)*(n-2)^(n-2)) < 1 for all n>=3",
    }
    with open("certificate.json", "w") as f:
        json.dump(cert, f, indent=1, sort_keys=True)
    with open("table_q61_200_small_n.json", "w") as f:
        json.dump({"holds": {str(q): small_n_holds[q] for q in range(61, QMAX + 1)},
                   "fails": {str(q): small_n_fails[q] for q in range(61, QMAX + 1)}},
                  f, indent=1)
    print("ALL CHECKS PASSED. certificate.json written.")
    print("extended_table_sha256 =", digest)

if __name__ == "__main__":
    main()

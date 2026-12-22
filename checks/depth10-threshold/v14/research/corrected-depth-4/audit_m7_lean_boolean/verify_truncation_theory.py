#!/usr/bin/env python3
"""Exact-integer verification of the Boolean truncation-defect claims.

All arithmetic uses Python int / math.comb (exact integers); no floats are
used anywhere in an assertion.

Claims checked in finite ranges (the all-q analytic proof is in
proof_truncation_theorem.md and the Lean development):

  (T1) F_q^(k) identity: original definition equals (q-k) C(n+k-2,k) - C(n+q-3,q-1).
  (T2) large n: for q>=5, n>=q+1, B_q(n)=Phi_q(n), Delta_q=Delta_{q-1}=0,
       Slack_q=0, all F_q^(k)(n)<=0 (max is 0 at k=q-1), M_noB<0.
  (T3) q=4 fails for every n>=2: Slack_4=-n(n-1)/2<0 and max F=0.
  (T4) middle interval: for all q in [8, QMAX] and
       ceil((q+2)/2) <= n <= q-2,
         max(max_k F_q^(k)(n), M_noB_q(n)) = F_q^(q-2)(n) = Slack_q(n) > 0.
       (For q=6,n=4 and q=7,n=5 the interval inequality already fails.)
  (T5) exact q<=60 hold table for n=2..q+5, reproduced from the definitions,
       with the interval property for 17<=q<=60 and boundary failures at n=q-1,q.
  (T6) small counterexamples (17,3) and (18,4) to the unqualified inequality.
  (T7) boundary n=q-1: Slack_q = Delta_q and F_q^(q-2) > Slack_q (failure),
       for q>=17.
"""
import sys
from math import comb

# ---------------------------------------------------------------------------
# Common definitions (exact integer arithmetic)
# ---------------------------------------------------------------------------

def bterm(q, n, k):
    """B_q^(k)(n) = (q-k)(n^2 - C(n+k-1,k))."""
    return (q - k) * (n * n - comb(n + k - 1, k))


def Bq(q, n):
    """B_q(n) = min_{1<=k<=q} B_q^(k)(n)."""
    return min(bterm(q, n, k) for k in range(1, q + 1))


def Phi(q, n):
    """Phi_q(n) = n^2 - C(n+q-2,q-1)."""
    return n * n - comb(n + q - 2, q - 1)


def Delta(q, n):
    return Phi(q, n) - Bq(q, n)


def Slack(q, n):
    return Delta(q, n) - Delta(q - 1, n)


def Fk(q, n, k):
    """F_q^(k)(n) for 2<=k<=q (original definition)."""
    return (q * comb(n + k - 2, k)
            - (n - 1) * comb(n + k - 2, k - 1)
            - comb(n + q - 3, q - 1))


def Fk_simpl(q, n, k):
    """Simplified identity (q-k) C(n+k-2,k) - C(n+q-3,q-1)."""
    return (q - k) * comb(n + k - 2, k) - comb(n + q - 3, q - 1)


def maxF(q, n):
    return max(Fk(q, n, k) for k in range(2, q + 1))


def noB(q, n):
    """M_noB_q(n) = -(n-1)n - C(n+q-3,q-1)."""
    return -(n - 1) * n - comb(n + q - 3, q - 1)


def holds(q, n):
    return max(maxF(q, n), noB(q, n)) <= Slack(q, n)


# ---------------------------------------------------------------------------
# Verification driver
# ---------------------------------------------------------------------------

def main():
    QMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 80
    fails = []

    # T1: F simplification identity
    for q in range(4, 61):
        for n in range(2, q + 6):
            for k in range(2, q + 1):
                if Fk(q, n, k) != Fk_simpl(q, n, k):
                    fails.append(("T1", q, n, k))
    print("T1 F identity checked for 4<=q<=60, 2<=n<=q+5:",
                  "PASS" if not fails else "FAIL")

    # T2: large n (all q up to QMAX, n up to q+25, plus q=5..60 full band)
    pre = len(fails)
    for q in range(5, QMAX + 1):
        for n in range(q + 1, q + 26):
            if bterm(q, n, q - 1) != Phi(q, n):
                fails.append(("T2 phi", q, n))
            if Bq(q, n) != Phi(q, n):
                fails.append(("T2 B=Phi", q, n))
            if Delta(q, n) != 0 or Delta(q - 1, n) != 0 or Slack(q, n) != 0:
                fails.append(("T2 delta", q, n))
            m = maxF(q, n)
            if m != 0:
                fails.append(("T2 maxF", q, n, m))
            if not all(Fk(q, n, k) <= 0 for k in range(2, q + 1)):
                fails.append(("T2 F<=0", q, n))
            if noB(q, n) >= 0:
                fails.append(("T2 noB", q, n))
            if not holds(q, n):
                fails.append(("T2 holds", q, n))
    print(f"T2 large-n theorem checked 5<=q<={QMAX}, q+1<=n<=q+25:",
                  "PASS" if len(fails) == pre else "FAIL")

    # T3: q=4 fails for every n>=2
    pre = len(fails)
    for n in range(2, 66):
        if Slack(4, n) != -(n * (n - 1)) // 2 or maxF(4, n) < 0:
            fails.append(("T3 values", n, Slack(4, n), maxF(4, n)))
        if holds(4, n):
            fails.append(("T3 holds", n))
    print("T3 q=4 fails for 2<=n<=65 with Slack=-n(n-1)/2 and maxF>=0:",
                  "PASS" if len(fails) == pre else "FAIL")

    # T4: middle interval theorem, q in [8,QMAX]
    pre = len(fails)
    for q in range(8, QMAX + 1):
        lo = (q + 3) // 2          # ceil((q+2)/2)
        for n in range(lo, q - 1):  # n <= q-2
            fqm2 = Fk(q, n, q - 2)
            if fqm2 <= 0:
                fails.append(("T4 pos", q, n, fqm2))
            if maxF(q, n) != fqm2:
                fails.append(("T4 maxF", q, n, maxF(q, n), fqm2))
            if Slack(q, n) != fqm2:
                fails.append(("T4 slack", q, n, Slack(q, n), fqm2))
            if noB(q, n) >= fqm2:
                fails.append(("T4 noB", q, n))
            if not holds(q, n):
                fails.append(("T4 holds", q, n))
    print(f"T4 middle interval checked 8<=q<={QMAX}, ceil((q+2)/2)<=n<=q-2:",
                  "PASS" if len(fails) == pre else "FAIL")

    # also record the two genuine failures inside the formal interval bounds
    interval_bad = [(q, n) for q in (6, 7)
                    for n in range((q + 3) // 2, q - 1) if not holds(q, n)]
    if interval_bad != [(6, 4), (7, 5)]:
        fails.append(("T4 small exceptions", interval_bad))
    print("T4' interval exceptions at (6,4),(7,5) only for q<8:",
                  "PASS" if interval_bad == [(6, 4), (7, 5)] else "FAIL")

    # T5: exact q<=60 hold table
    table = {}
    for q in range(4, 61):
        hold = [n for n in range(2, q + 6) if holds(q, n)]
        table[q] = hold
        if q >= 17:
            lo = (q + 3) // 2
            if any(n not in hold for n in range(lo, q - 1)):
                fails.append(("T5 interval", q))
            if (q - 1) in hold or q in hold:
                fails.append(("T5 boundary holds", q))
        for n in range(q + 1, q + 6):
            if q >= 5 and n not in hold:
                fails.append(("T5 large", q, n))
    # small counterexamples from the record
    if not (max(maxF(17, 3), noB(17, 3)) == 64 and Slack(17, 3) == 52):
        fails.append(("T6 17,3", maxF(17, 3), Slack(17, 3)))
    if not (max(maxF(18, 4), noB(18, 4)) == 375 and Slack(18, 4) == 354):
        fails.append(("T6 18,4", maxF(18, 4), Slack(18, 4)))
    print("T5/T6 exact q<=60 table, interval, boundary and witnesses:",
                  "PASS" if not any(f[0].startswith(("T5", "T6")) for f in fails) else "FAIL")
    print("  sporadic small-n holds (q<=30):")
    for q in range(4, 31):
        lo = (q + 3) // 2
        small = [n for n in table[q] if n < lo]
        print(f"    q={q:2d} small_hold={small}")

    # T7: boundary n=q-1 for q>=17: Slack=Delta_q, maxF = F_{q-2} > Slack
    pre = len(fails)
    for q in range(17, min(QMAX, 80) + 1):
        n = q - 1
        if Slack(q, n) != Delta(q, n):
            fails.append(("T7 slack", q))
        if not (maxF(q, n) == Fk(q, n, q - 2) and maxF(q, n) > Slack(q, n)):
            fails.append(("T7 fail", q, maxF(q, n), Slack(q, n)))
        if holds(q, n):
            fails.append(("T7 holds", q, n))
    print("T7 boundary n=q-1 fails with maxF=F_{q-2}>Slack=Delta_q:",
                  "PASS" if len(fails) == pre else "FAIL")

    # T8: boundary n=q fails for 5<=q<=QMAX (Slack=0, maxF>0)
    pre = len(fails)
    for q in range(5, QMAX + 1):
        n = q
        if Slack(q, n) != 0:
            fails.append(("T8 slack", q, Slack(q, n)))
        if not (maxF(q, n) == Fk(q, n, q - 2) and maxF(q, n) > 0):
            fails.append(("T8 maxF", q, maxF(q, n)))
        if holds(q, n):
            fails.append(("T8 holds", q, n))
    print(f"T8 boundary n=q fails for 5<=q<={QMAX} (Slack=0<maxF=F_{{q-2}}):",
                  "PASS" if len(fails) == pre else "FAIL")

    if fails:
        print("FAILURES:", len(fails))
        for f in fails[:20]:
            print("  ", f)
        return 1
    print("ALL TRUNCATION THEORY FINITE CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())

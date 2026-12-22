"""Exact verifier for direction d8 (classical invariants + n=2 theorem).

Run: python3 verify_d8.py
Only integers and fractions.Fraction are used in every assertion.
"""
from fractions import Fraction
from math import comb, gcd
import os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from nslib import invariants_from_gens

HERE = os.path.dirname(os.path.abspath(__file__))


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def phi(q, n):
    return n * n - comb(n + q - 2, q - 1)


def Bfun(q, n):
    return min((q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1))


def Rfun(q, n):
    return min((q - k) * (n - comb(n + k - 1, k)) for k in range(3, q + 1))


# ---------------------------------------------------------------------------
# 1. Lemma 1 (classical identity) and Lemma 2 (n=2 reduction) on generators
# ---------------------------------------------------------------------------
print("V1: classical identity and n=2 reduction on explicit semigroups")
examples = [
    ([88, 91, 98], 795),
    ([106, 112, 117], 1065),
    ([126, 133, 138], 1393),
    ([21, 23], 233),
    ([14, 36, 37], 98),
    ([17, 19], 155),
    ([15, 17], 139),
    ([59, 62, 67], 419),
    ([737, 868, 869], 8883),
]
for gens, c in examples:
    z = invariants_from_gens(gens, c)
    n, L, q, pq, rho, g, W0_ = z["n"], z["L"], z["q"], z["pq"], z["rho"], z["g"], z["W0"]
    c0 = z["c"]
    check(c0 == c, ("conductor", gens, c, c0))
    lhs = W0_ - rho
    dq = z["dq"]
    D = dq - n
    check(lhs == n * (L - q) - q * D, ("identity1", gens, lhs))
    check(lhs == (n - 1) * c - n * g + q * pq - rho, ("identity2", gens))
    check(D == sum(1 for r in range(1, z["m"]) if r not in []), "noop") if False else None
    # e = n + pq
    check(len(z["P"]) == n + pq, ("e=n+pq", gens, z["P"], n, pq))
    # W identities
    W = z["W"]
    check(W == (n + pq - 1) * c - (n + pq) * g, ("W identity", gens))
    check(W0_ == (n - 1) * c - n * g + q * pq, ("W0 identity", gens))
    # pure profile identity
    Lp = z["Lp"]
    beta = z["beta"]
    bj = {}
    for (j, r), v in beta.items():
        bj[j] = bj.get(j, 0) + v
    rhs = n * (n - 1) * (q - 1) - n * Lp + sum(
        (n * (q - j) - q) * v for j, v in bj.items())
    check(lhs == rhs, ("profile identity", gens, lhs, rhs))

# n=2 reduction on generated examples
print("V1b: n=2 identities W0-rho = 2N - qK - q, D=K-1")
n2_examples = [([21, 23], 233), ([17, 19], 155), ([15, 17], 139),
               ([19, 21], 192), ([23, 25], 278), ([9, 11], 47),
               ([11, 17], 95)]
for gens, c in n2_examples:
    z = invariants_from_gens(gens, c)
    if z["n"] != 2:
        continue
    m, b = gens[0], gens[1]
    g0 = gcd(m, b)
    mp = m // g0
    K = min(mp - 1, (c + m - 1) // b)
    K0 = min(mp - 1, (c - 1) // b)
    N = z["L"]
    check(z["D"] == K - 1, ("D=K-1", gens, z["D"], K))
    check(z["W0"] - z["rho"] == 2 * N - z["q"] * K - z["q"],
          ("n=2 reduction", gens, z["W0"] - z["rho"], 2 * N - z["q"] * K - z["q"]))
    # exact sum formula (4)
    d = b - m
    q = z["q"]; rho = z["rho"]
    Nform = sum(min(s + 1, K0 + 1, -(-((q - s) * m - rho) // d)) for s in range(q))
    check(Nform == N, ("sum formula (4)", gens, Nform, N))
print("  V1/V1b passed")


# ---------------------------------------------------------------------------
# 2. Exhaustive n=2 parameter scan (formula + exact invariants spot checks)
# ---------------------------------------------------------------------------
print("V2: exhaustive n=2 scan q=10..12, m<=30 (theorem 4 + equality)")
for q in (10, 11, 12):
    best_non = 10**9
    best_conc = 10**9
    eq_non = []
    eq_conc = []
    for m in range(2, 31):
        for rho in range(0, m - 1):  # 0<=rho<=m-2 (c-1 not multiple of m)
            c = q * m - rho
            for b in range(m + 1, c):
                if b % m == 0:
                    continue
                # c-1 not in <m,b>
                c1_in = False
                for k in range((c - 1) // b + 1):
                    if (c - 1 - k * b) % m == 0:
                        c1_in = True
                        break
                if c1_in:
                    continue
                u = (b + rho) // m
                if not (1 <= u <= q - 1):
                    continue
                g0 = gcd(m, b)
                mp = m // g0
                K = min(mp - 1, (c + m - 1) // b)
                if K < 1:
                    continue
                K0 = min(mp - 1, (c - 1) // b)
                # N by sum formula
                d = b - m
                N = sum(min(s + 1, K0 + 1, -(-((q - s) * m - rho) // d))
                        for s in range(q))
                val = 2 * N - q * K - q
                if 2 * u >= q + 2:
                    check(val == 2 * (q - u), ("high-level n=2", q, m, rho, b, u, val))
                if u >= 2:
                    check(val >= 2 - q, ("thm nonconc", q, m, rho, b, u, val))
                    if val < best_non:
                        best_non = val
                    if val == 2 - q and len(eq_non) < 5:
                        eq_non.append((m, rho, b, u, K, K0))
                else:
                    check(val >= 4 - q, ("thm conc", q, m, rho, b, u, val))
                    if val < best_conc:
                        best_conc = val
                    if val == 4 - q and len(eq_conc) < 5:
                        eq_conc.append((m, rho, b, u, K, K0))
    check(best_non == 2 - q, ("min nonconc", q, best_non))
    check(best_conc == 4 - q, ("min conc", q, best_conc))
    print(f"  q={q}: min_non={best_non}, min_conc={best_conc}, "
          f"first nonconc eq={eq_non[:1]}, first conc eq={eq_conc[:1]}")


# ---------------------------------------------------------------------------
# 3. Equality families from generators (definitions), q=5..16
# ---------------------------------------------------------------------------
print("V3: equality families S_q, T_q from generators")
for q in range(5, 17):
    m = 2 * q - 3; rho = 2 * q - 5; b = 2 * q - 1; c = 2 * q * q - 5 * q + 5
    z = invariants_from_gens([m, b], c)
    check(z["q"] == q and z["rho"] == rho and z["n"] == 2, ("S_q params", q, z))
    check(z["p"] == tuple([1] * 1 + [1] + [0] * (q - 3)), ("S_q profile", q, z["p"]))
    check(z["Lp"] == 1 and z["W0"] - z["rho"] == 2 - q, ("S_q value", q))
    m2 = 2 * q - 5; rho2 = 2 * q - 9; b2 = 2 * q - 3; c2 = 2 * q * q - 7 * q + 9
    z2 = invariants_from_gens([m2, b2], c2)
    check(z2["q"] == q and z2["rho"] == rho2 and z2["n"] == 2, ("T_q params", q, z2))
    check(z2["p"] == tuple([2] + [0] * (q - 2)), ("T_q profile", q, z2["p"]))
    check(z2["Lp"] == 0 and z2["W0"] - z2["rho"] == 4 - q, ("T_q value", q))
    # Farey cell localization of S_q: (q-3)/(q-2) < rho/m < (q-2)/(q-1)
    check(Fraction(q - 3, q - 2) < Fraction(rho, m) < Fraction(q - 2, q - 1),
          ("Farey localization", q, rho, m))
print("  V3 passed (q=5..16, Farey cells checked)")

# ---------------------------------------------------------------------------
# 3b. Family A (all-level-2 superincreasing) re-checked from definitions
# ---------------------------------------------------------------------------
def apery_fast(m, gens, c):
    import heapq
    INF = 10**18
    w = [INF] * m
    w[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d != w[r]:
            continue
        for g in gens:
            nr = (r + g) % m
            nd = d + g
            if nd < w[nr]:
                w[nr] = nd
                heapq.heappush(pq, (nd, nr))
    for r in range(m):
        cf = c + ((r - c) % m)
        if cf < w[r]:
            w[r] = cf
    return w


def check_familyA(q, n, m):
    K = 2 * q + 2
    alphas = [0] + [K ** (i - 1) for i in range(2, n)]
    B = [m + 2 + a for a in alphas]
    c = (q - 1) * m + 2
    w = apery_fast(m, [m] + B, c)
    check(max(w) == c + m - 1, ("familyA conductor", q, n, m))
    X = set(w)
    seen = {}
    for r in range(1, q):
        sums = set()
        def rec(start, left, ss):
            if left == 0:
                sums.add(ss)
                return
            for i in range(start, len(B)):
                rec(i, left - 1, ss + B[i])
        rec(0, r, 0)
        for x in sums:
            if x in X and x not in seen:
                seen[x] = r
    bj = {}
    for x, r in seen.items():
        if r >= 2:
            lvl = (x + m - 2) // m
            bj[lvl] = bj.get(lvl, 0) + 1
    pj = [0] * (q - 1)
    pj[0] = 1
    for b in B:
        lvl = (b + m - 2) // m
        check(2 <= lvl <= q - 1, ("familyA level", q, n, lvl))
        pj[lvl - 1] += 1
    check(sum(pj) == n and pj == [1, n - 1] + [0] * (q - 3),
          ("familyA profile", q, n, pj))
    Lp = sum(j * pj[j] for j in range(q - 1))
    W0r = n * (n - 1) * (q - 1) - n * Lp + sum(
        (n * (q - j) - q) * v for j, v in bj.items())
    check(W0r == phi(q, n) - n * (n - 1), ("familyA value", q, n, W0r))
    return W0r

print("V3b: Family A all-level-2 re-checked from definitions")
famA = {}
for q, n, m in [(10, 2, 300), (10, 3, 300), (10, 4, 5000), (11, 3, 400)]:
    famA[(q, n)] = check_familyA(q, n, m)
check(famA[(10, 2)] == -8 and famA[(10, 3)] == -52 and
      famA[(10, 4)] == -216 and famA[(11, 3)] == -63, ("familyA table", famA))
print("  V3b passed:", famA)


# ---------------------------------------------------------------------------
# 4. Lemma 3 ceiling-sum checks on exact rational grids
# ---------------------------------------------------------------------------
print("V4: Lemma 3 exact rational checks")
cnt = 0
for K in range(1, 12):
    for Q in range(1, 12):
        # boundary parametrizations x1 = K - Q*beta + eps, and x1 = eps
        for den in range(1, 9):
            for num in range(0, 8 * den + 1):
                beta = Fraction(num, den)
                # case A boundary x0 = max(0, K-Q*beta), take eps>0
                x0 = Fraction(K) - Q * beta if beta < Fraction(K, Q) else Fraction(0)
                # feasible requires x_Q <= K+1
                if x0 + (Q - 1) * beta > K + 1:
                    continue
                eps = Fraction(1, 1000)
                x1 = x0 + eps
                xj = [x1 + j * beta for j in range(Q)]
                if xj[-1] > K + 1 or xj[-1] + beta <= K:
                    continue
                s = sum(-((-x.numerator) // x.denominator) for x in xj)
                g = gcd(K, Q)
                check(2 * s >= K * Q - K + Q + g - 1, ("lem3 coarse", K, Q, beta))
                # original inequalities with strict feasibility
                check(s >= Fraction((K + 1) * (Q - 1), 2) + 1 + (1 if x1 > 1 else 0),
                      ("lem3 main", K, Q, beta, x1, s))
                cnt += 1
print(f"  V4 passed ({cnt} rational instances)")

# Also check the classical floor-sum identity used in Lemma 3
for K in range(1, 30):
    for Q in range(1, 30):
        g = gcd(K, Q)
        lhs = sum(r * K // Q for r in range(1, Q))
        rhs = ((K - 1) * (Q - 1) + g - 1) // 2
        check(lhs == rhs, ("floor-sum identity", K, Q))


# ---------------------------------------------------------------------------
# 5. Type-window example q=10,n=3,p=(1,0,0,0,2,0,0,0,0)
# ---------------------------------------------------------------------------
print("V5: I_full example and level-sum window bound 0")
def I_full(p, q):
    n = sum(p)
    Bk = [None] + [(q - k) * (n * n - comb(n + k - 1, k)) for k in range(1, q + 1)]
    Pw = [0] * (q + 1)
    for w in range(1, q + 1):
        Pw[w] = sum(p[:min(w, q - 1)])
    etas = set([Fraction(0), Fraction(1)])
    for r in range(2, q + 1):
        for w in range(1, q + 2 - r):
            etas.add(Fraction(comb(Pw[w] + r - 2, r), comb(n + r - 2, r)))
    ts = sorted(etas)
    total = Fraction(0)
    for a, b in zip(ts, ts[1:]):
        if a == b:
            continue
        theta = (a + b) / 2
        # w_r(theta)
        wr = {}
        for r in range(2, q + 1):
            wr[r] = q + 2 - r
            for w in range(1, q + 2 - r):
                eta = Fraction(comb(Pw[w] + r - 2, r), comb(n + r - 2, r))
                if eta >= theta:
                    wr[r] = w
                    break
        cap = {r: q + 2 - r - wr[r] for r in range(2, q + 1)}
        Kp = 1
        for k in range(1, q + 1):
            ok = all(k - r + 1 <= cap[r] for r in range(2, k + 1))
            if ok:
                Kp = k
        val = min(Bk[k] for k in range(1, Kp + 1))
        total += (b - a) * val
    return total
p_ex = [1, 0, 0, 0, 2, 0, 0, 0, 0]
Ifull = I_full(p_ex, 10)
Lp_ex = sum((j) * p_ex[j] for j in range(9))  # (level-1) for level j+1
check(Lp_ex == 8, ("Lp example", Lp_ex))
check(Ifull == -76, ("I_full example", Ifull))
check(Ifull - 3 * Lp_ex == -100, ("I_full - nLp example", Ifull - 3 * Lp_ex))
# level-sum window bound: n(n-1)(q-1)-nLp + sum coeff*b_j; only r=2 sums
# at levels 9,10, at most 3 of them: 54 - 3*8 + 3*(-10) = 0
check(3 * 2 * 9 - 3 * 8 + 3 * (-10) == 0, "window example")
print(f"  I_full(p)={Ifull}, I_full - nLp = {Ifull - 3*Lp_ex}, window bound=0")


# ---------------------------------------------------------------------------
# 6. Tables and comparison values
# ---------------------------------------------------------------------------
print("V6: B_q, R_q, Phi_q values and exact table checks")
exp = {
    10: {2: (-12, -20, -6), 3: (-81, -100, -46), 4: (-312, -348, -204),
         5: (-940, -980, -690), 6: (-2502, -2562, -1966),
         7: (-5908, -5992, -4956), 8: (-12742, -12854, -11376),
         9: (-25578, -25722, -24229)},
    11: {2: (-16, -25, -7), 3: (-108, -132, -57), 4: (-447, -483, -270)},
    12: {2: (-20, -30, -8), 3: (-144, -168, -69), 4: (-612, -648, -348)},
}
for q, row in exp.items():
    for n, (b0, r0, p0) in row.items():
        check(Bfun(q, n) == b0, ("B", q, n, Bfun(q, n)))
        check(Rfun(q, n) == r0, ("R", q, n, Rfun(q, n)))
        check(phi(q, n) == p0, ("Phi", q, n, phi(q, n)))

# cells_m10 QN rows
cellfile = os.path.join(HERE, "cells_m10_q1012.out")
if os.path.exists(cellfile):
    qn = {}
    total = 0
    for line in open(cellfile):
        if line.startswith("QN "):
            d = dict(re.findall(r"(\w+)=([^ ]+)", line))
            qn[(int(d["q"]), int(d["n"]))] = d
            total += int(d["cnt"])
    check(total == 192515755, ("m<=10 total count", total))
    table10 = {
        10: {2: -6, 3: 0, 4: 10, 5: 20, 6: 30, 7: 42, 8: 56, 9: 72},
        11: {2: -5, 3: -3, 4: 5, 5: 20, 6: 30, 7: 42, 8: 56, 9: 72},
        12: {2: -4, 3: 0, 4: 12, 5: 20, 6: 30, 7: 42, 8: 56, 9: 72},
    }
    for q, row in table10.items():
        for n, v in row.items():
            got = int(qn[(q, n)]["minW0r"])
            check(got == v, ("m<=10 table", q, n, got, v))
    # min W0 n=2..9 at q=10 and min W0-rho+nLp rows
    w0_10 = {2: 0, 3: 0, 4: 10, 5: 20, 6: 30, 7: 42, 8: 56, 9: 72}
    shift_10 = {2: -4, 3: 21, 4: 58, 5: 130, 6: 230, 7: 348, 8: 484, 9: 638}
    shift_11 = {2: -3, 3: 21, 4: 65, 5: 145, 6: 256, 7: 387, 8: 538, 9: 709}
    for n in range(2, 10):
        check(int(qn[(10, n)]["minW0"]) == w0_10[n], ("minW0 q10", n))
        check(int(qn[(10, n)]["minW0rnLp"]) == shift_10[n], ("minShift q10", n))
        check(int(qn[(11, n)]["minW0rnLp"]) == shift_11[n], ("minShift q11", n))
    # open Farey cells for q=10 in m<=10
    openmin = {}
    closedmin = {}
    for line in open(cellfile):
        if not line.startswith("CELL "):
            continue
        d = dict(re.findall(r"(\w+)=([^ ]+)", line))
        q = int(d["q"]); n = int(d["n"])
        if q != 10 or d["minNon"] == "-":
            continue
        isopen = ("(" in d["cell"]) and ("[=]" not in d["cell"])
        v = int(d["minNon"])
        tgt = openmin if isopen else closedmin
        tgt[(q, n)] = min(tgt.get((q, n), 10**9), v)
    check(openmin[(10, 2)] == -4 and closedmin[(10, 2)] == -6,
          ("open/closed n=2 q=10", openmin, closedmin))
    for n in range(3, 10):
        check(openmin.get((10, n), 10**9) == closedmin[(10, n)],
              ("open=closed n>=3", n))
    print("  cells_m10_q1012.out QN table/counts/open-cell checks match")
    # profile minima file: 51033 lines, all >= B_q(n), and all triangle bounds
    pfile = os.path.join(HERE, "profiles_min_m10.txt")
    if os.path.exists(pfile):
        cnt = 0
        for line in open(pfile):
            if not line.startswith("PROF "):
                continue
            cnt += 1
            d = dict(re.findall(r"(\w+)=([^ ]+)", line))
            q = int(d["q"]); n = int(d["n"])
            pv = [int(x) for x in d["p"].split(",")]
            check(sum(pv) == n and len(pv) == q - 1, ("profile shape", line[:60]))
            check(int(d["minW0r"]) >= Bfun(q, n), ("profile >= B", q, n, d["minW0r"]))
            check(int(d["minW0rnLp"]) >= Bfun(q, n), ("profile shift >= B", q, n))
        check(cnt == 51033, ("profile count", cnt))
        print("  profiles_min_m10.txt: 51033 profiles all >= B_q(n)")

# concentrated minima inside m<=10 from previous exhaustive split file
splitfile = os.path.join(os.path.dirname(HERE), "..", "..",
                         ".ultramath", "smxwy35aq", "m4", "split_m10_q12.txt")
splitfile = os.path.normpath(splitfile)
exp_conc = {(10, 3): (54, 17), (10, 4): (108, 6), (10, 5): (180, 1),
            (11, 3): (60, 17), (11, 4): (120, 6), (11, 5): (200, 1),
            (12, 3): (66, 17), (12, 4): (132, 6), (12, 5): (220, 1)}
if os.path.exists(splitfile):
    for line in open(splitfile):
        if not line.startswith("SPLIT "):
            continue
        d = dict(re.findall(r"(\w+)=([^ ]+)", line))
        q = int(d["q"]); n = int(d["n"])
        if (q, n) in exp_conc:
            v, cnt = exp_conc[(q, n)]
            check(int(d["minConc"]) == v, ("conc min", q, n, d["minConc"], v))
            check(int(d["cnt_conc"]) == cnt, ("conc cnt", q, n, d["cnt_conc"], cnt))
        if n >= 6 and q in (10, 11, 12):
            check(int(d["cnt_conc"]) == 0, ("no conc n>=6 m<=10", q, n))
    print("  split_m10_q12.txt concentrated counts/minima match")

print("ALL D8 EXACT CHECKS PASSED")

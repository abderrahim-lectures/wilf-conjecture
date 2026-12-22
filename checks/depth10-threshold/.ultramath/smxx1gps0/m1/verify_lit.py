#!/usr/bin/env python3
"""Exact literature cross-check verifier (integers only; no floating point).

Scope
-----
1. Verifies the Eliahou-Fromentin (arXiv:1710.03623v1) q=4 families and the
   five published near-misses.
2. Re-verifies the project-known refutation of Conjecture 4.3 of that paper
   (paper/wilf-conjecture.tex Proposition prop:D; MEMORY.md): the m=10 member
   S_10 = <10,12,13,41> of S_m=<m,m+2,m+3> union [3m+2,inf) has profile
   (1,2,0), q=4, rho=8, W0-rho=-3.
3. Verifies the q=10,11,12 non-concentrated witnesses quoted in
   results/corrected-q1112.md and compares them with the concentrated
   global minima Phi_q(n).
4. Parses the saved exact Kunz enumerations (read-only) and checks:
   - Eliahou-Fromentin Conjecture 4.2 (W0 >= -C(n,3)) on all q=4 rows;
   - non-concentrated argmins at q=10 (n=3..9) and q=11,12;
   - the q=4,n=3 minimum W0-rho=-3 matches our explicit witness.
5. Verifies the published first-Kunz-layer staircase inequality on all
   witnesses and the elementary domination |L| >= q+(q-1)(p1-1)+(q-2)p2.
6. Re-derives Lemma 1.1 of results/general-profiles.md on the witnesses
   (exact b_j expansion).

Run from any directory:
    python3 .ultramath/smxx1gps0/m1/verify_lit.py
Exit code 0 iff every exact assertion passes.
"""

from math import comb
import os
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", ".."))
CHECKS = 0


def check(cond, msg):
    global CHECKS
    CHECKS += 1
    if not cond:
        raise AssertionError(msg)


def C(n, k):
    if k < 0 or k > n:
        return 0
    return comb(n, k)


def Phi(q, n):
    return n * n - C(n + q - 2, q - 1)


def Bq(q, n):
    return min((q - k) * (n * n - C(n + k - 1, k)) for k in range(1, q + 1))


def Rq(q, n):
    return min((q - k) * (n - C(n + k - 1, k)) for k in range(3, q + 1))


# ---------------------------------------------------------------------------
# Semigroup construction and invariants from the definitions
# ---------------------------------------------------------------------------

def closure_from_generators(gens, t=None, B=None):
    """S = <gens> union [t,inf), restricted to [0,B].  Returns (S, m, c)."""
    gens = sorted(gens)
    m = gens[0]
    if B is None:
        B = max(5000, 20 * max(gens) + 20 * (t or 0) + 1000)
    reach = [False] * (B + 1)
    reach[0] = True
    for x in range(1, B + 1):
        ok = False
        for g in gens:
            if x >= g and reach[x - g]:
                ok = True
                break
        reach[x] = ok
    if t is not None:
        for x in range(t, B + 1):
            reach[x] = True
    # conductor: largest missing + 1; require a full tail of length m
    gaps = [x for x in range(B + 1) if not reach[x]]
    # require last m integers all present
    check(all(reach[B - j] for j in range(m)), "tail not full; increase B")
    c = (gaps[-1] + 1) if gaps else 0
    # make sure c <= B-m
    check(c <= B - m, "conductor too close to B")
    S = {x for x in range(B + 1) if reach[x]}
    return S, m, c


def primitive_set(S, B):
    """Primitives in S cap [1,B] from the definition (not a sum of two in S+)."""
    Slist = sorted(S)
    Sset = S
    P = []
    for x in Slist:
        if x == 0:
            continue
        if x > B:
            break
        decomp = False
        # check a+b=x with a,b in S, a,b>0; only need a <= x//2 and a >= min positive
        for a in Slist:
            if a == 0:
                continue
            if 2 * a > x:
                break
            if (x - a) in Sset and x - a > 0:
                decomp = True
                break
        if not decomp:
            P.append(x)
    return P


def invariants_from_S(S, m, c):
    q = (c + m - 1) // m
    rho = q * m - c
    B = max(max(S), c + 2 * m)
    P = primitive_set(S, c + m - 1)
    Pset = set(P)
    L = sorted(x for x in S if x < c)
    PinL = [x for x in P if x < c]
    n = len(PinL)
    p = [0] * q
    for x in PinL:
        j = (x + rho) // m
        check(0 <= j < q, "primitive level out of range")
        p[j] += 1
    p = p[1:]
    dq = 0
    for x in range(c, c + m):
        if x in S and x not in Pset:
            dq += 1
    W0 = n * len(L) - q * dq + rho
    W = len(P) * len(L) - c
    # alpha_j
    X = []
    for i in range(m):
        # smallest x == i mod m in S
        x = i
        while x <= c + m and x not in S:
            x += m
        check(x <= c + m, "Apery search failed")
        X.append(x)
    check(len(set(X)) == m and len(set(x % m for x in X)) == m, "Apery residues")
    alpha = []
    for j in range(q + 1):
        cnt = 0
        for x in X:
            if j * m - rho <= x < (j + 1) * m - rho:
                if j <= q - 1:
                    cnt += 1
                else:
                    if x not in Pset:
                        cnt += 1
        alpha.append(cnt)
    check(sum(alpha) == dq, "d_q != sum alpha_i")
    check(sum((q - i) * alpha[i] for i in range(q)) == len(L), "|L| != sum (q-i)alpha_i")
    Lp = sum((j) * p[j] for j in range(len(p)))  # index 0 is j=1 -> coeff j-1=0
    return dict(S=S, m=m, c=c, q=q, rho=rho, P=P, Pset=Pset, L=L, PinL=PinL,
                n=n, p=tuple(p), dq=dq, W0=W0, W0mr=W0 - rho, W=W,
                X=X, alpha=alpha, Lp=Lp)


def invariants_from_gens(gens, t=None):
    S, m, c = closure_from_generators(gens, t=t)
    return invariants_from_S(S, m, c)


def invariants_from_kunz(m, k):
    """k = (x_1,...,x_{m-1}), w_i = i + m*x_i."""
    check(len(k) == m - 1, "kunz length")
    w = [0] + [i + m * k[i - 1] for i in range(1, m)]
    check(len(set(x % m for x in w)) == m, "kunz residues")
    c = max(w) - m + 1
    B = c + 4 * m + 20
    S = set()
    for r in range(m):
        x = w[r]
        y = x
        while y <= B:
            S.add(y)
            y += m
    # check closure on a window
    Sl = sorted(S)
    for a in Sl:
        for b in Sl:
            if a + b > B:
                break
            if a + b <= c + 2 * m:
                check(a + b in S, "not closed")
    return invariants_from_S(S, m, c)


# ---------------------------------------------------------------------------
# Lemma 1.1 expansion check (exact b_j from minimal length)
# ---------------------------------------------------------------------------

def lemma_1_1_data(inv):
    S, P, Pset, m, c = inv["S"], inv["P"], inv["Pset"], inv["m"], inv["c"]
    q, rho, n, Lp = inv["q"], inv["rho"], inv["n"], inv["Lp"]
    Bset = [x for x in P if x < c and x != m]
    maxx = c + m - 1
    # BFS reachable sums by number of summands from Bset
    cur = {0}
    minlen = {}
    r = 0
    while cur and r < 2 * q + 5:
        r += 1
        nxt = set()
        for x in cur:
            for b in Bset:
                y = x + b
                if y <= maxx and y not in minlen and y != 0:
                    nxt.add(y)
        for y in nxt:
            minlen[y] = r
        cur = nxt
    # beta_{j,r}
    beta = {}
    for x in inv["X"]:
        if x == 0 or x in Pset:
            continue
        # find minimal r >= 2 with x sum of r elements of Bset
        cur = {0}
        found = None
        for r in range(1, 2 * q + 6):
            nxt = set()
            for y in cur:
                for b in Bset:
                    z = y + b
                    if z <= x:
                        nxt.add(z)
            cur = nxt
            if x in cur:
                found = r
                break
        check(found is not None and found >= 2, "decomposition length not found")
        j = (x + rho) // m
        beta[(j, found)] = beta.get((j, found), 0) + 1
    b = {}
    for (j, r), cnt in beta.items():
        b[j] = b.get(j, 0) + cnt
    rhs = n * (n - 1) * (q - 1) - n * Lp
    for j, cnt in b.items():
        rhs += (n * (q - j) - q) * cnt
    check(rhs == inv["W0"] - inv["rho"], "Lemma 1.1 expansion failed")
    return beta, b


# ---------------------------------------------------------------------------
# Parsing the saved exact enumeration outputs
# ---------------------------------------------------------------------------

def parse_enum_file(path):
    rows = {}
    if not os.path.exists(path):
        return rows
    with open(path) as fh:
        for line in fh:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            d = {}
            for tok in line.split():
                if "=" in tok:
                    key, val = tok.split("=", 1)
                    d[key] = val
            if "q" not in d:
                continue
            q = int(d["q"])
            n = int(d["n"])
            argpj = tuple(int(x) for x in d.get("argpj", "").strip(",").split(",") if x != "")
            rows[(q, n)] = dict(
                cnt=int(d["cnt"]),
                minW0mr=int(d["minW0_minus_rho"]),
                minW0=int(d["minW0"]),
                B=int(d["B"]),
                Phi=int(d["Phi"]),
                R=int(d["R"]),
                argm=int(d["argm"]),
                argk=tuple(int(x) for x in d.get("argk", "").strip(",").split(",") if x != ""),
                argpj=argpj,
            )
    return rows


def profile_from_argpj(argpj):
    # argpj has leading p_0=0 then p_1,...,p_{q-1}
    check(len(argpj) >= 2 and argpj[0] == 0, "argpj layout")
    return tuple(argpj[1:])


def is_concentrated(p):
    return all(x == 0 for x in p[1:])


# ---------------------------------------------------------------------------
# Main checks
# ---------------------------------------------------------------------------

def main():
    print("== A. arithmetic identities ==")
    for n in range(1, 201):
        check(Bq(4, n) == -C(n, 3), f"B4(n) != -C(n,3) at n={n}")
    print("PASS: B_4(n) = -binom(n,3) for 1<=n<=200")

    btab = {10: {2: -12, 3: -81, 4: -312}, 11: {2: -16, 3: -108, 4: -447},
            12: {2: -20, 3: -144, 4: -612}}
    ptab = {10: {2: -6, 3: -46, 4: -204}, 11: {2: -7, 3: -57, 4: -270},
            12: {2: -8, 3: -69, 4: -348}}
    for q in btab:
        for n in btab[q]:
            check(Bq(q, n) == btab[q][n], f"B table q={q} n={n}")
            check(Phi(q, n) == ptab[q][n], f"Phi table q={q} n={n}")
    print("PASS: B_q, Phi_q tables for q=10,11,12, n=2,3,4")

    print("== B. Eliahou-Fromentin q=4 examples and Conjecture 4.3 refutation ==")
    near = [
        ((14, 22, 23), 56, 35),
        ((16, 25, 26), 64, 53),
        ((17, 26, 28), 68, 62),
        ((17, 27, 28), 68, 62),
        ((18, 28, 29), 72, 71),
    ]
    for gens, t, Wexp in near:
        inv = invariants_from_gens(gens, t=t)
        check(inv["m"] == gens[0] and inv["c"] == t, f"near-miss conductor {gens}")
        check(inv["q"] == 4 and inv["rho"] == 0, f"near-miss q/rho {gens}")
        check(inv["n"] == 3 and inv["p"] == (3, 0, 0), f"near-miss profile {gens}")
        check(inv["W0"] == -1 and inv["W0mr"] == -1, f"near-miss W0 {gens}")
        check(inv["W"] == Wexp, f"near-miss W {gens}")
        lemma_1_1_data(inv)
    print("PASS: five near-misses (m,c,q,rho,profile,W0,W) and Lemma 1.1 expansion")

    # explicit refutation witness: m=10, Kunz x=(4,1,1,2,2,2,3,3,3)
    invk = invariants_from_kunz(10, [4, 1, 1, 2, 2, 2, 3, 3, 3])
    invg = invariants_from_gens((10, 12, 13, 41))
    for key in ("m", "c", "q", "rho", "n", "p", "dq", "W0", "W0mr", "W", "Lp"):
        check(invk[key] == invg[key], f"kunz/generator mismatch at {key}")
    inv = invg
    check(inv["m"] == 10 and inv["c"] == 32 and inv["q"] == 4 and inv["rho"] == 8,
          "witness (m,c,q,rho)")
    check(inv["n"] == 3 and inv["p"] == (1, 2, 0), "witness profile")
    check(len(inv["L"]) == 11 and inv["dq"] == 9, "witness L,d_q")
    check(inv["W0"] == 5 and inv["W0mr"] == -3 and inv["W"] == 12, "witness W0,W")
    check(inv["alpha"] == [1, 0, 2, 3, 3], "witness alpha")
    check(inv["X"] == [0, 41, 12, 13, 24, 25, 26, 37, 38, 39], "witness Apery")
    lemma_1_1_data(inv)
    # P cap L = {10,12,13}; 12 is in I_2 = [12,22), so P cap L not subset S_1=I_1=[2,12)
    check(12 in inv["PinL"] and (12 + inv["rho"]) // inv["m"] == 2,
          "witness non-concentrated level")
    check(inv["W0mr"] == -3 < -C(3, 3) == -1, "Conjecture 4.3 contradiction")
    print("PASS: S=<10,12,13,41>, profile (1,2,0), W0-rho=-3 < -1 = -C(3,3)")
    print("      (m=10 member of the project family S_m in paper Prop. prop:D;")
    print("       refutes Eliahou-Fromentin Conjecture 4.3; Conjecture 4.2 not contradicted)")

    # Eliahou-Fromentin Prop 3.3 family, n=4: A'={0,1,9} B3, r=9,k=10,m=86
    m, k, r = 86, 10, 9
    a = (3 * m + k) // 2
    A = [a + x for x in (0, 1, 9)]
    tv = 4 * m
    inv4 = invariants_from_gens(tuple([m] + A), t=tv)
    check(inv4["m"] == m and inv4["c"] == tv and inv4["q"] == 4 and inv4["rho"] == 0,
          "EF n=4 family parameters")
    check(inv4["n"] == 4 and inv4["p"] == (4, 0, 0), "EF n=4 profile")
    check(inv4["W0"] == -C(4, 3) == -4 and inv4["W0mr"] == -4, "EF n=4 W0")
    check(inv4["W"] >= 9, "EF W bound")
    lemma_1_1_data(inv4)
    print("PASS: EF Prop 3.3 instance n=4: m=86, W0=-4=-C(4,3), profile (4,0,0)")

    print("== C. q>=10 non-concentrated witnesses vs concentrated minima ==")
    wit = [
        ((88, 91, 98), 795, 10, 3, (1, 2) + (0,) * 7, -52),
        ((106, 112, 117), 1065, 11, 3, (1, 2) + (0,) * 8, -63),
        ((126, 133, 138), 1393, 12, 3, (1, 2) + (0,) * 9, -75),
        ((21, 23), 233, 12, 2, (1, 1) + (0,) * 9, -10),
    ]
    for gens, t, qexp, nexp, pexp, wmrexp in wit:
        inv = invariants_from_gens(gens, t=t)
        check(inv["q"] == qexp and inv["n"] == nexp, f"witness q,n {gens}")
        check(tuple(inv["p"]) == pexp, f"witness profile {gens}")
        check(not is_concentrated(inv["p"]), f"witness concentrated {gens}")
        check(inv["W0mr"] == wmrexp, f"witness W0-rho {gens}")
        check(inv["W0mr"] < Phi(qexp, nexp), f"witness not below Phi {gens}")
        check(inv["W0mr"] >= Bq(qexp, nexp), f"witness below B {gens}")
        lemma_1_1_data(inv)
        print(f"PASS: q={qexp} n={nexp} {gens}_{t}: profile={inv['p']} "
              f"W0-rho={inv['W0mr']} < Phi={Phi(qexp,nexp)} (B={Bq(qexp,nexp)})")

    print("== D. saved exact enumeration checks ==")
    f1 = os.path.join(ROOT, "research/corrected-general-q10/sharpness/small_cell_min_m10_q10.out")
    f2 = os.path.join(ROOT, "research/corrected-general-q10/sharpness/small_cell_min_m8_q12.out")
    rows1 = parse_enum_file(f1)
    rows2 = parse_enum_file(f2)
    check(rows1 and rows2, "enumeration outputs not found")
    # q=4: Conjecture 4.2 check W0 >= -C(n,3); and non-concentrated argmins
    for name, rows in (("m<=10", rows1), ("m<=8", rows2)):
        q4 = {n: d for (q, n), d in rows.items() if q == 4}
        check(q4, f"no q=4 rows in {name}")
        for n, d in sorted(q4.items()):
            check(d["minW0"] >= -C(n, 3), f"Conjecture 4.2 fails {name} n={n}")
            p = profile_from_argpj(d["argpj"])
            check(sum(p) == n, f"argpj sum {name} n={n}")
            if n >= 2:
                check(not is_concentrated(p), f"q=4 non-concentrated argmin {name} n={n}")
        print(f"PASS: {name} q=4: minW0 >= -C(n,3) on {len(q4)} rows; "
              "all n>=2 argmins non-concentrated")
    d43 = rows1[(4, 3)]
    check(d43["minW0mr"] == -3, "m<=10 q=4 n=3 min W0-rho")
    check(profile_from_argpj(d43["argpj"]) == (1, 2, 0), "m<=10 q=4 n=3 argmin profile")
    print("PASS: m<=10 q=4 n=3 minimum W0-rho=-3 at profile (1,2,0), matching witness")

    # q=10 table and non-concentrated argmins
    expect10 = {3: 0, 4: 10, 5: 20, 6: 30, 7: 42, 8: 56, 9: 72}
    for n, val in expect10.items():
        d = rows1[(10, n)]
        check(d["minW0mr"] == val, f"q=10 n={n} min W0-rho")
        p = profile_from_argpj(d["argpj"])
        check(sum(p) == n and not is_concentrated(p), f"q=10 n={n} argmin profile")
    print("PASS: q=10 n=3..9 minima 0,10,20,30,42,56,72 all attained by non-concentrated argmins")

    # q=11,12 rows in second file (m<=8)
    expect11 = {3: -3, 4: 11, 5: 20, 6: 30, 7: 42}
    expect12 = {3: 0, 4: 12, 5: 20, 6: 30, 7: 42}
    for n, val in expect11.items():
        d = rows2[(11, n)]
        check(d["minW0mr"] == val, f"q=11 n={n} min W0-rho")
        check(not is_concentrated(profile_from_argpj(d["argpj"])), f"q=11 n={n} concentrated argmin")
    for n, val in expect12.items():
        d = rows2[(12, n)]
        check(d["minW0mr"] == val, f"q=12 n={n} min W0-rho")
        check(not is_concentrated(profile_from_argpj(d["argpj"])), f"q=12 n={n} concentrated argmin")
    print("PASS: q=11,12 m<=8 minima and non-concentrated argmins")

    print("== E. first-Kunz-layer staircase bound and Apéry domination ==")
    all_invs = [ininv for ininv in
                [invariants_from_gens(g, t=t) for g, t, _ in near]]
    all_invs += [invg, inv4]
    all_invs += [invariants_from_gens(g, t=t) for g, t, _, _, _, _ in wit]
    for inv in all_invs:
        m, c, q, rho, p = inv["m"], inv["c"], inv["q"], inv["rho"], inv["p"]
        S = inv["S"]
        eta = len([x for x in S if m < x < 2 * m])
        eta_rho = len([x for x in S if m < x < 2 * m - rho])
        lhs = len(inv["L"])
        check(lhs >= q + (q - 2) * eta + eta_rho, "first Kunz layer bound failed")
        check(eta_rho == (p[0] - 1 if p else 0), "eta_rho != p1-1")
        p2 = p[1] if len(p) > 1 else 0
        check(eta <= (p[0] - 1 if p else 0) + p2, "eta > (p1-1)+p2")
        # Apéry domination bound
        check(q + (q - 2) * eta + eta_rho <= q + (q - 1) * (p[0] - 1) + (q - 2) * p2,
              "staircase not dominated by Apery partial sum")
        check(q + (q - 1) * (p[0] - 1) + (q - 2) * p2 <= len(inv["L"]),
              "Apery partial sum bound failed")
    print(f"PASS: first-Kunz-layer staircase bound and domination on {len(all_invs)} witnesses")

    print("== F. further published examples ==")
    # Eliahou 2017 example: S = <10,15>_23, |L|=9, q=3, profile (2,1)? check from definitions
    inv1015 = invariants_from_gens((10, 15), t=23)
    check(inv1015["m"] == 10 and inv1015["c"] == 23 and inv1015["q"] == 3,
          "<10,15>_23 invariants")
    check(inv1015["W0"] >= 0, "<10,15>_23 W0")
    # Eliahou-Marín-Aragón / Eliahou Theorem 7.5 example S=<5,13>_22: |L|=7, rho=3, profile (1,0,1,0), W0=rho-1=2
    inv513 = invariants_from_gens((5, 13), t=22)
    check(inv513["c"] == 22 and inv513["q"] == 5 and inv513["rho"] == 3,
          "<5,13>_22 invariants")
    check(len(inv513["L"]) == 7, "<5,13>_22 |L|")
    check(tuple(inv513["p"]) == (1, 0, 1, 0), "<5,13>_22 profile")
    check(inv513["W0"] == 2, "<5,13>_22 W0=rho-1")
    print("PASS: published examples <10,15>_23 and <5,13>_22")

    print(f"ALL {CHECKS} EXACT CHECKS PASSED")


if __name__ == "__main__":
    main()

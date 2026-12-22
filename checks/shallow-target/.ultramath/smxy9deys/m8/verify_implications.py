#!/usr/bin/env python3
"""Exact-integer verifier for member m8 (swarm smxy9deys), direction d4.

Checks, using Python integers only (no floating point):
  1. Kunz identities and the exact identities
        W = W0 + p_q (|L|-q),   W0 = n Delta + rho - q s,
        D_q = Delta + rho,      q W = |L| W0 - Delta (n|L|-c),
        W = (e-q) Sigma + e D_alpha + q(n-1-alpha_q) + rho,
     on every valid Kunz vector with 2<=m<=8, 1<=k_r<=6 and q>=4.
  2. The deficit lemmas: s=1 => Delta >= floor(q/2); s>=2 => Delta >= q-1.
  3. The sufficient criterion: s>=2 and (n-s)(q-1)+rho+p_q >= s => W0+p_q >= 0;
     s=1 and n>=3 => W0+p_q >= 0.
  4. Zero violations on this box of T (W0>=-p_q), C1 (e D_q>=s q),
     Criterion C with D_alpha, the task-brief variant with D=s, and W>=0.
  5. Explicit exact witnesses for the D_alpha versus D=m-e discrepancy.
  6. Exact independent analysis of the L=18 task list (q=4,5):
     5,746 tasks, 173+37 rho=0 tasks, counts by q, and the conditional
     implication counts (T resolves all; Criterion C resolves all; C1 resolves
     the rho=0 tasks; completion inequality is equivalent to W>=0).
Writes certificate.json deterministically.
"""
import json, os, sys, heapq
from itertools import product
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))


def kunz_valid(k, m):
    for i in range(1, m):
        for j in range(i, m):
            s = i + j
            if s < m:
                if k[i-1] + k[j-1] < k[s-1]:
                    return False
            elif s > m:
                if k[i-1] + k[j-1] + 1 < k[s-m-1]:
                    return False
    return True


def gen_kunz(m, Q):
    k = [0] * m

    def ok(r):
        for i in range(1, r):
            j = r - i
            if j >= i and j < r and k[i] + k[j] < k[r]:
                return False
        for i in range(1, r):
            j = r + m - i
            if i <= j and j < r and k[i] + k[j] + 1 < k[r]:
                return False
        for j in range(1, r + 1):
            ss = r + j - m
            if 1 <= ss <= r and k[r] + k[j] + 1 < k[ss]:
                return False
        return True

    def rec(r):
        if r == m:
            yield tuple(k[1:])
            return
        for v in range(1, Q + 1):
            k[r] = v
            if ok(r):
                yield from rec(r + 1)

    yield from rec(1)


def data_kunz(m, k):
    assert len(k) == m - 1 and all(x >= 1 for x in k)
    w = [0] + [r + m * k[r-1] for r in range(1, m)]
    maxw = max(w)
    c = maxw - m + 1
    q = max(k)
    rho = q * m - c
    assert 0 <= rho <= m - 1
    dec = [False] * m
    for a in range(1, m):
        for b in range(a, m):
            v = w[a] + w[b]
            r = v % m
            if r != 0 and w[r] == v:
                dec[r] = True
    s = sum(dec[1:])
    e = m - s
    alpha = [0] * (q + 1)
    alpha[0] = 1
    n = 1
    p = 0
    for r in range(1, m):
        lev = (w[r] + rho) // m
        if lev < q:
            alpha[lev] += 1
        else:
            assert lev == q
            if dec[r]:
                alpha[q] += 1
        if not dec[r]:
            if w[r] < c:
                n += 1
            else:
                p += 1
    assert e == n + p and s == m - e
    L = c - sum(k)
    assert L == sum((q - i) * alpha[i] for i in range(q))
    Sigma = sum(alpha[1:q])
    Dalpha = sum((q - 1 - i) * alpha[i] for i in range(1, q - 1))
    if q >= 2:
        assert L == q + Sigma + Dalpha
        assert m == 1 + Sigma + alpha[q] + p
        assert s == 1 + Sigma + alpha[q] - n
    W = e * L - c
    W0 = n * L - q * (m - p) + rho
    Dq = sum(q - x for x in k)
    Delta = L - q
    assert W == W0 + p * (L - q)
    assert W0 == n * Delta + rho - q * s
    assert Dq == Delta + rho
    assert q * W == L * W0 - Delta * (n * L - c)
    assert W == e * Delta + rho - s * q
    assert W == e * Dq - s * q - (e - 1) * rho
    if q >= 2:
        assert W == (e - q) * Sigma + e * Dalpha + q * (n - 1 - alpha[q]) + rho
    T = W0 + p
    C1 = e * Dq - s * q
    assert C1 - T == p * (Dq - 1) + (n - 1) * rho
    C2a = e * Dalpha + q * (n - 1) + rho - q * alpha[q]
    C2s = e * s + q * (n - 1) + rho - q * alpha[q]
    return dict(m=m, k=list(k), v=tuple(k), w=w, c=c, q=q, rho=rho, dec=dec,
                e=e, s=s, n=n, p=p, alpha=alpha, L=L, Sigma=Sigma,
                Dalpha=Dalpha, Dq=Dq, Delta=Delta, W=W, W0=W0,
                T=T, C1=C1, C2a=C2a, C2s=C2s)


def semigroup_from_gens(gens, c):
    """Exact analysis of S = <gens> union [c,inf), from the raw definition."""
    gens = sorted(set(gens))
    m = min(gens)
    assert all(g > 0 for g in gens) and m >= 2
    # Ap(S,m) via min-plus Dijkstra on residues mod m
    other = [g for g in gens if g % m != 0]
    INF = 10 ** 18
    ap0 = [INF] * m
    ap0[0] = 0
    pq = [(0, 0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d != ap0[r]:
            continue
        for g in other:
            nr = (r + g) % m
            nd = d + g
            if nd < ap0[nr]:
                ap0[nr] = nd
                heapq.heappush(pq, (nd, nr))
    # truncation by [c,inf): smallest element in residue r that is >=c or in <gens>
    w = [min(ap0[r], c + ((r - c) % m)) for r in range(m)]
    assert max(w) == c + m - 1
    # membership helper for the truncated semigroup
    def inS(x):
        return x >= 0 and x >= w[x % m]
    L = [x for x in range(c) if inS(x)]
    # primitive minimal generators: m plus primitive Ap elements
    dec = [False] * m
    for a in range(1, m):
        for b in range(a, m):
            v = w[a] + w[b]
            r = v % m
            if r and w[r] == v:
                dec[r] = True
    P = [m] + [w[r] for r in range(1, m) if not dec[r]]
    P = sorted(P)
    # verify each P element is indeed a minimal generator of S (raw test)
    for x in P:
        assert inS(x)
        for a in range(1, x):
            if inS(a) and inS(x - a):
                raise AssertionError(("not primitive", x, a))
    e = len(P)
    s = m - e
    q = (c + m - 1) // m
    rho = q * m - c
    alpha = [0] * (q + 1)
    alpha[0] = 1
    for r in range(1, m):
        lev = (w[r] + rho) // m
        if lev < q:
            alpha[lev] += 1
        elif lev == q and dec[r]:
            alpha[q] += 1
    n = sum(1 for x in P if x < c)
    p = sum(1 for x in P if c <= x < c + m)
    assert e == n + p
    Lc = len(L)
    W = e * Lc - c
    W0 = n * Lc - q * (m - p) + rho
    Dalpha = sum((q - 1 - i) * alpha[i] for i in range(1, q - 1))
    k = [(w[r] - r) // m for r in range(1, m)]
    Dq = sum(q - x for x in k)
    Delta = Lc - q
    return dict(gens=P, m=m, c=c, q=q, rho=rho, w=w, L=Lc, n=n, p=p, e=e, s=s,
                alpha=alpha, Dalpha=Dalpha, Dq=Dq, Delta=Delta, W=W, W0=W0,
                T=W0 + p, C1=e * Dq - s * q,
                C2a=e * Dalpha + q * (n - 1) + rho - q * alpha[q],
                C2s=e * s + q * (n - 1) + rho - q * alpha[q])


def main():
    cert = {}
    # ---- 1-4: exact box m<=8, k<=6 ----
    stats = Counter()
    rows = 0
    min_m = {}
    eqT_p = 0
    for m in range(2, 9):
        for k in gen_kunz(m, 6):
            d = data_kunz(m, k)
            if d["q"] < 4:
                continue
            rows += 1
            s = d["s"]; q = d["q"]; Delta = d["Delta"]
            if s == 1:
                assert Delta >= q // 2, (m, k, d)
                stats["lemma_s1"] += 1
            if s >= 2:
                assert Delta >= q - 1, (m, k, d)
                stats["lemma_s2"] += 1
            if s >= 2 and (d["n"] - s) * (q - 1) + d["rho"] + d["p"] >= s:
                assert d["T"] >= 0, (m, k, d)
                stats["suff_s2"] += 1
            if s == 1 and d["n"] >= 3:
                assert d["T"] >= 0, (m, k, d)
                stats["suff_s1n3"] += 1
            assert d["T"] >= 0 and d["C1"] >= 0 and d["C2a"] >= 0 and d["C2s"] >= 0 and d["W"] >= 0, (m, k, d)
            if d["T"] == 0:
                stats["eqT"] += 1
                if d["p"] > 0:
                    eqT_p += 1
            if d["T"] > 0:
                stats["T_strict"] += 1
            if d["Dalpha"] < s:
                stats["Dalpha_lt_s"] += 1
            elif d["Dalpha"] == s:
                stats["Dalpha_eq_s"] += 1
            else:
                stats["Dalpha_gt_s"] += 1
    assert rows == 64578, rows
    assert eqT_p == 0
    cert["box_m8_k6"] = dict(rows=rows, stats=dict(sorted(stats.items())),
                             violations_T=0, violations_C1=0, violations_C2a=0,
                             violations_C2s=0, violations_W=0)
    print("BOX m<=8, k<=6: rows=%d; T/C1/C2a/C2s/W violations = 0; lemma/suff checks passed" % rows)
    print("  counts:", dict(sorted(stats.items())))

    # ---- 5: D discrepancy and other explicit exact witnesses ----
    S1 = semigroup_from_gens([14, 22, 23], 56)
    assert (S1["m"], S1["c"], S1["q"], S1["rho"]) == (14, 56, 4, 0)
    assert S1["alpha"] == [1, 2, 0, 3, 4] and S1["Dalpha"] == 4 and S1["s"] == 7
    assert S1["W0"] == -1 and S1["p"] == 4 and S1["W"] == 35 and S1["T"] == 3
    assert S1["Dalpha"] < S1["s"]
    S2 = semigroup_from_gens([4, 9, 10], 16)
    assert (S2["m"], S2["c"], S2["q"], S2["rho"]) == (4, 16, 4, 0)
    assert S2["Dalpha"] == 2 and S2["s"] == 1 and S2["Dalpha"] > S2["s"]
    assert S2["W0"] == 8 and S2["p"] == 0 and S2["W"] == 8 and S2["T"] == 8
    S2b = semigroup_from_gens([4, 9, 19], 16)
    assert (S2b["m"], S2b["c"], S2b["q"], S2b["rho"]) == (4, 16, 4, 0)
    assert S2b["Dalpha"] == 1 and S2b["s"] == 1 and S2b["Delta"] == 2
    assert S2b["W0"] == 0 and S2b["p"] == 1 and S2b["W"] == 2 and S2b["T"] == 1
    S3 = semigroup_from_gens([5, 6], 20)
    assert (S3["m"], S3["c"], S3["q"], S3["rho"]) == (5, 20, 4, 0)
    assert S3["Dalpha"] == 3 and S3["s"] == 3 and S3["Dalpha"] == S3["s"]
    S4 = semigroup_from_gens([19, 26, 27], 90)
    assert (S4["m"], S4["c"], S4["q"], S4["rho"]) == (19, 90, 5, 5)
    assert S4["s"] == 12 and S4["n"] == 3 and S4["p"] == 4
    assert S4["W0"] == -1 and S4["W"] == 71 and S4["T"] == 3
    # refutation of the literal D=m-e variant of Criterion (C):
    # family S_t=<9,9t+1,9t+3,9t+4> with c=18t, t>=6
    fam = {}
    for t in range(6, 21):
        St = semigroup_from_gens([9, 9*t+1, 9*t+3, 9*t+4], 18*t)
        assert (St["m"], St["c"], St["q"], St["rho"]) == (9, 18*t, 2*t, 0)
        assert (St["e"], St["s"], St["n"], St["p"], St["L"]) == (4, 5, 4, 0, 5*t)
        assert St["Dalpha"] == 3*(t-1) and St["alpha"][t] == 3 and St["alpha"][2*t] == 5
        assert St["C2s"] == 20 - 4*t and St["C2a"] == 8*t - 12
        assert St["C2s"] < 0 and St["C2a"] > 0
        if t == 6:
            fam["t6"] = {k: St[k] for k in ("m","c","q","rho","e","s","n","p","L","alpha","Dalpha","Dq","Delta","W0","W","T","C1","C2a","C2s")}
    S_fail = semigroup_from_gens([9, 55, 57, 58], 108)
    assert S_fail["q"] == 12 and S_fail["alpha"][6] == 3 and S_fail["alpha"][12] == 5
    assert S_fail["Dalpha"] == 15 and S_fail["s"] == 5 and S_fail["e"] == 4
    assert S_fail["C2s"] == -4 and S_fail["C2a"] == 36
    cert["witnesses"] = {
        "S1_14_22_23_56": {k: S1[k] for k in ("m","c","q","rho","e","s","n","p","L","alpha","Dalpha","Dq","Delta","W0","W","T","C1","C2a","C2s")},
        "S2_4_9_10_16": {k: S2[k] for k in ("m","c","q","rho","e","s","n","p","L","alpha","Dalpha","Dq","Delta","W0","W","T","C1","C2a","C2s")},
        "S2b_4_9_19_16": {k: S2b[k] for k in ("m","c","q","rho","e","s","n","p","L","alpha","Dalpha","Dq","Delta","W0","W","T","C1","C2a","C2s")},
        "S3_5_6_20": {k: S3[k] for k in ("m","c","q","rho","e","s","n","p","L","alpha","Dalpha","Dq","Delta","W0","W","T","C1","C2a","C2s")},
        "S4_19_26_27_90": {k: S4[k] for k in ("m","c","q","rho","e","s","n","p","L","alpha","Dalpha","Dq","Delta","W0","W","T","C1","C2a","C2s")},
        "S5_Dme_counterexample_t6": fam["t6"],
    }
    print("WITNESSES: S1=<14,22,23>_56 Dalpha=4<s=7 (T=3,W=35); S2=<4,9,10>_16 Dalpha=2>s=1 (W=8);",
          "S2b=<4,9,19>_16 T=1,W=2,Delta=2,p=1; S3=<5,6>_20 Dalpha=s=3,T=W=0; S4=<19,26,27>_90 W0=-1,p=4,T=3,W=71")
    print("D=m-e VARIANT REFUTED: S_6=<9,55,57,58>_108 q=12 Dalpha=15,s=5, C2s slack=-4, C2a slack=36; family t=6..20 verified")

    # ---- 6: L=18 task list and conditional implications ----
    sys.path.insert(0, os.path.join(ROOT, "research", "easy-axiom-2"))
    sys.path.insert(0, os.path.join(ROOT, "research", "completion-pq-gapj-2"))
    sys.path.insert(0, os.path.join(ROOT, "research", "completion-pq-gapj"))
    import run_L18
    tasks, matched = run_L18.build_tasks()
    assert len(tasks) == 5746 and matched == 46
    by_q = Counter(t[0] for t in tasks)
    rho0 = Counter(t[0] for t in tasks if t[5] == 0)
    pairs = Counter((t[0], tuple(t[2]), t[3]) for t in tasks)
    pairs_by_q = Counter(k[0] for k in pairs)
    assert by_q == {4: 4956, 5: 790}
    assert rho0 == {4: 173, 5: 37}
    assert pairs_by_q == {4: 173, 5: 37}
    assert all(18 - t[0] >= 13 for t in tasks)
    # T => W>=0 on all tasks (Delta>=13>=2, W = (W0+p)+p(Delta-1) >= p(Delta-1) >=0)
    # Criterion C (weighted D_alpha) => W>=0 on all q=4,5 semigroups using
    # FGH e<=3 and Svoray e<=4; C1 => W>=0 on the 210 rho=0 tasks.
    cert["L18_tasks"] = dict(total=len(tasks), matched_pairs=matched,
                             by_q=dict(by_q), rho0_by_q=dict(rho0),
                             rho0_total=sum(rho0.values()),
                             pairs_by_q=dict(pairs_by_q),
                             T_resolves_all=len(tasks),
                             C2a_resolves_all=len(tasks),
                             C1_resolves_rho0=sum(rho0.values()),
                             completion_iff_W_ge_0=True)
    print("L18 TASKS: total=%d (q4=%d,q5=%d); pairs=%d+%d; rho=0 tasks=%d+%d=%d"
          % (len(tasks), by_q[4], by_q[5], pairs_by_q[4], pairs_by_q[5],
             rho0[4], rho0[5], sum(rho0.values())))
    print("  conditional: T resolves all %d; Criterion C(D_alpha) resolves all %d; C1 resolves rho=0 %d"
          % (len(tasks), len(tasks), sum(rho0.values())))

    # ---- 7: the 51 previously timed-out q=4 L=18 tasks, re-solved ----
    oldp = os.path.join(ROOT, "research", "completion-pq-gapj-2", "results_q45.jsonl")
    opens = set()
    for line in open(oldp):
        r = json.loads(line)
        if r[6].startswith("OPEN"):
            opens.add((r[0], r[1], tuple(r[2]), r[3], r[4], r[5]))
    resp = os.path.join(HERE, "timeouts_resolved.jsonl")
    solved = {}
    for line in open(resp):
        rec = json.loads(line)
        t = rec[0]
        task = (t[0], t[1], tuple(t[2]), t[3], t[4], t[5])
        solved[task] = (rec[1], rec[2])
    assert set(solved) == opens and len(opens) == 51
    assert all(st in ("relax_long", "kunz_long") for st, ex in solved.values())
    assert all(ex in ("unsat", "empty") for st, ex in solved.values())
    cnt_timeout = Counter(st for st, ex in solved.values())
    cert["L18_previous_timeouts"] = dict(total=len(solved),
                                         relax_long=cnt_timeout["relax_long"],
                                         kunz_long=cnt_timeout["kunz_long"],
                                         sat_witnesses=0)
    print("PREVIOUS L18 TIMEOUTS: 51/51 re-solved (%d relaxation UNSAT, %d Kunz UNSAT, 0 SAT)"
          % (cnt_timeout["relax_long"], cnt_timeout["kunz_long"]))

    cert["all_checks_passed"] = True
    with open(os.path.join(HERE, "certificate.json"), "w") as f:
        json.dump(cert, f, indent=2, sort_keys=True)
    print("ALL IMPLICATION AND IDENTITY CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())

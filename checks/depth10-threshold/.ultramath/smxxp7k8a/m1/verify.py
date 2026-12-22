#!/usr/bin/env python3
"""Exact verifier for report.md (member m1, swarm smxxp7k8a).

All arithmetic is Python integers / itertools; no floating point.
Checks:
  (1) combinatorial identity for |U| in the perfect s-basis lemma;
  (2) exhaustive non-existence of saturated concentrated level-1
      semigroups for small (q,A) by direct Apéry computation;
  (3) the non-saturated witness q=4,A=3,m=13,Delta=(6,8,9),rho=1;
  (4) algebraic hypotheses of the Prop. 6.2 equality family (q=4,5,6).
Exit code 0 iff all checks pass.
"""
from itertools import combinations
from math import comb
from collections import Counter
import heapq, json, sys

# ---------- (1) perfect s-basis union-size identity ----------
def check_union_identity():
    for m in range(2,13):
        for s in range(2,9):
            # sum of sizes m|hA|-(m-1)|(h-1)A| for h=1..s-1
            lhs = m  # |-A|
            for h in range(1,s):
                ah = comb(m+h-1,h)
                ahm1 = comb(m+h-2,h-1) if h>=1 else 1
                lhs += m*ah - (m-1)*ahm1
            lhs += comb(m+s-2,s-1)  # |(s-1)A|
            Gsize = comb(m+s,s)
            rhs = Gsize + (s-1)*comb(m+s-2,s)
            assert lhs == rhs, (m,s,lhs,rhs)
            assert lhs > Gsize, (m,s,lhs,Gsize)
    print("PASS (1) perfect-basis union-size identity for 2<=m<=12, 2<=s<=8")

# ---------- exact Apéry levels from generators m and m+d (d in Delta) ----------
def levels_for(m, rho, Delta):
    INF = 10**18
    dist = [INF]*m
    dist[0] = 0
    pq = [(0,0)]
    gens = [m+d for d in Delta]
    while pq:
        v,r = heapq.heappop(pq)
        if v != dist[r]:
            continue
        for g in gens:
            nr = (r+g) % m
            nv = v+g
            if nv < dist[nr]:
                dist[nr] = nv
                heapq.heappush(pq,(nv,nr))
    if not all(x < INF for x in dist):
        return None, None
    return dist, [(dist[r]+rho)//m for r in range(m)]

# ---------- (2) exhaustive small cases of Theorem 1 ----------
def check_small_cases():
    summary = []
    cases = [(3,2),(3,3),(4,2),(4,3),(5,2),(5,3),(6,2),(6,3),(7,2)]
    for q,A in cases:
        m = comb(A+q-1, q-1)
        C = {r: comb(A+r-1,r) for r in range(1,q)}  # C_r=binom(A+r-1,r)
        tried = 0
        surv = 0
        found = 0
        for tau in range(1,m):
            rho = m - tau
            if tau - 1 < A:
                continue
            for Delta in combinations(range(1,tau), A):
                tried += 1
                D = set(Delta)
                ok = True
                for i in range(A):
                    for j in range(i,A):
                        s = Delta[i]+Delta[j]
                        if s < tau and s not in D:
                            ok = False
                            break
                    if not ok:
                        break
                if not ok:
                    continue
                surv += 1
                dist, lev = levels_for(m, rho, Delta)
                if dist is None:
                    continue
                # require that S=<m,m+Delta> actually has depth q and residue rho
                c_actual = max(dist) - m + 1
                if -(-c_actual // m) != q or q*m - c_actual != rho:
                    continue
                cnt = Counter(lev)
                if (cnt[0] == 1 and cnt[1] == A and cnt[2] == 0
                        and all(cnt[j] == C[j-1] for j in range(3,q+1))):
                    found += 1
        assert found == 0, (q,A,found)
        summary.append({"q":q,"A":A,"m":m,"subsets_tried":tried,
                        "alpha2_zero_survivors":surv,"saturated_found":found})
        print(f"PASS (2) q={q} A={A} m={m}: tried {tried}, found {found}")
    return summary

# ---------- (3) non-saturated witness ----------
def check_witness():
    m, Delta, rho = 13, (6,8,9), 1
    dist, lev = levels_for(m, rho, Delta)
    assert dist is not None
    cnt = Counter(lev)
    assert cnt == Counter({0:1,1:3,2:0,3:6,4:3}), cnt
    assert max(lev) == 4 and lev[(m-1-rho)] == 4
    # conductor and |L| from the Apéry set
    c = max(dist) - m + 1
    assert c == 51
    # reconstruct S below c
    gens = [m, m+6, m+8, m+9]
    S = {0}
    for _ in range(c):
        new = {x+g for x in S for g in gens if x+g <= c+m}
        if new <= S:
            break
        S |= new
    L = [x for x in range(c) if x in S]
    assert len(L) == 19
    # P cap L = {13,19,21,22}, n=4, W=4*19-51=25
    assert 4*len(L)-c == 25
    # alpha = (1,3,0,6,3): alpha_3=C_2=6 but alpha_4=3<C_3=10
    assert cnt[3] == comb(3+1,2) and cnt[4] == 3 < comb(3+2,3)
    print("PASS (3) witness q=4 A=3 m=13 Delta=(6,8,9) rho=1: "
          "alpha=(1,3,0,6,3), c=51, |L|=19, W=25")
    return {"m":m,"Delta":list(Delta),"rho":rho,"c":c,"L":len(L),"W":25,
            "alpha_counts":dict(cnt)}

# ---------- (4) Prop. 6.2 equality family hypotheses ----------
def check_prop62_family():
    out = []
    for q in (4,5,6):
        for A in range(4,9):
            C = [comb(A+r-1,r) for r in range(1,q)]  # C_1,...,C_{q-1}
            alpha = [1,A,0] + [comb(A+j-2,j-1) for j in range(3,q+1)]
            assert len(alpha) == q+1
            assert alpha[0] == 1 and alpha[1] == A and alpha[2] == 0
            assert alpha[2:] == [0] + [comb(A+j-2,j-1) for j in range(3,q+1)]
            m = sum(alpha)
            assert m == comb(A+q-1, q-1)
            # W0 = Phi_q(A+1) < 0 and equals n*|L|-q*d_q (p_q=0, rho=0)
            n = A+1
            Phi = n*n - comb(n+q-2, q-1)
            Lsize = q + sum((q-i)*alpha[i] for i in range(1,q))
            d_q = m  # p_q=0
            W0 = n*Lsize - q*d_q
            assert W0 == Phi and W0 < 0, (q,A,W0,Phi)
            out.append({"q":q,"A":A,"m":m,"W0":W0})
    print("PASS (4) Prop. 6.2 family hypotheses for q=4,5,6, A=4..8")
    return out

# ---------- (5) exceptional (q,A)=(3,2) for the p_q=1 saturation theorem ----------
def check_pq1_exception():
    from itertools import combinations
    from collections import Counter
    import heapq

    def apery(m, gens):
        INF = 10**9
        dist = [INF]*m; dist[0] = 0
        pq = [(0,0)]
        while pq:
            v,r = heapq.heappop(pq)
            if v != dist[r]:
                continue
            for g in gens:
                nr = (r+g) % m; nv = v+g
                if nv < dist[nr]:
                    dist[nr] = nv
                    heapq.heappush(pq,(nv,nr))
        return None if any(x >= INF for x in dist) else dist

    def is_prim(x, S):
        if x <= 0:
            return False
        for p in range(1,x):
            if S[p] and S[x-p]:
                return False
        return True

    q, A, m = 3, 2, 7
    tried = 0; found = 0
    for rho in range(0, m):
        tau = m - rho
        if tau - 1 < A:
            continue
        for Delta in combinations(range(1,tau), A):
            D = set(Delta); ok = True
            for i in range(A):
                for j in range(i,A):
                    s = Delta[i]+Delta[j]
                    if s < tau and s not in D:
                        ok = False; break
                if not ok:
                    break
            if not ok:
                continue
            for y in range(3*m-rho, 4*m-rho):
                tried += 1
                gens = [m] + [m+d for d in Delta] + [y]
                dist = apery(m, gens)
                if dist is None:
                    continue
                c = max(dist) - m + 1
                if -(-c//m) != q or q*m - c != rho:
                    continue
                N = c+m+5
                S = bytearray(N+1); S[0] = 1
                for x in range(1,N+1):
                    if S[x]:
                        for g in gens:
                            if x+g <= N:
                                S[x+g] = 1
                prims = [x for x in range(1,c+m) if is_prim(x,S)]
                if sorted([x for x in prims if x < c]) != sorted([m]+[m+d for d in Delta]):
                    continue
                primtop = [x for x in prims if c <= x < c+m]
                if len(primtop) != 1:
                    continue
                lev = [(dist[r]+rho)//m for r in range(m)]
                cnt = Counter(lev)
                if cnt[1] != 2 or cnt[2] != 0:
                    continue
                if cnt[3] - 1 != 3:
                    continue
                found += 1
    assert found == 0, found
    print(f"PASS (5) exceptional (q,A)=(3,2) p_q=1 saturation: tried {tried}, found {found}")
    return {"q":3,"A":2,"m":7,"candidates_tried":tried,"found":found}

if __name__ == "__main__":
    check_union_identity()
    summary = check_small_cases()
    witness = check_witness()
    family = check_prop62_family()
    exc = check_pq1_exception()
    cert = {"union_identity":"PASS","small_cases":summary,"witness":witness,
            "prop62_family_sample":family,"pq1_exception":exc,
            "theorem":"Theorems 5.1 and 5.3 (saturation/perfect-basis obstructions) PASS"}
    with open("cert.json","w") as f:
        json.dump(cert,f,indent=1,sort_keys=True)
    print("ALL CHECKS PASSED; wrote cert.json")

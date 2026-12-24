#!/usr/bin/env python3
"""Independent audit of m6's sumset/carry claims (exact integers)."""
from fractions import Fraction as F
from genus_tree import enumerate_by_genus
from ns_ref import ns_from_gens, ns_from_gens_and_conductor, NS

def levels_data(S):
    m, q, rho = S.m, S.q, S.rho
    ell = {}
    eps = {}
    for i, w in enumerate(S.A):
        ell[i] = (w + rho) // m
        eps[i] = 1 if i + rho >= m else 0
        if m > 1:
            assert w == i + m*(ell[i] - eps[i]), (S.A, i, ell[i], eps[i])
    assert max(ell.values()) == q
    return ell, eps

def kappa_res(a, b, m, eps):
    c0 = (a + b) % m
    delta = 1 if a + b >= m else 0
    return eps[c0] + delta - eps[a] - eps[b]

def check_carry_theorems(G=12):
    by, total = enumerate_by_genus(G, verbose=False)
    nS = 0; bad = 0
    for gg in range(G + 1):
        for S in by[gg]:
            if S.m == 1 or S.q == 0: continue
            nS += 1
            m, q, rho = S.m, S.q, S.rho
            ell, eps = levels_data(S)
            # Theorem 1 (1.1) all a,b
            for a in range(m):
                for b in range(m):
                    c0 = (a + b) % m
                    k = kappa_res(a, b, m, eps)
                    assert k in (-1, 0, 1), (m, rho, a, b, k)
                    if not (ell[c0] <= ell[a] + ell[b] + k):
                        bad += 1
            # exact shifted level sets Alev_j = {i - m*eps_i : ell_i == j}
            Alev = {j: set(i - m*eps[i] for i in range(m) if ell[i] == j) for j in range(q+1)}
            # (1.2): for x in A_i, y in A_j compute x⊕y and check level <= min(q,i+j+kappa)
            for i in range(q+1):
                for j in range(q+1):
                    if not Alev[i] or not Alev[j]: continue
                    for x in Alev[i]:
                        for y in Alev[j]:
                            k = (x + y + rho) // m
                            assert k in (-1, 0, 1), (m, rho, x, y, k)
                            z = x + y - k*m
                            assert -rho <= z < m - rho
                            r = z % m
                            assert z == r - m*eps[r]
                            assert ell[r] <= min(q, i + j + k), (S.A, i, j, x, y, ell[r], k)
                            if i+j+k <= q:
                                assert z in Alev[ell[r]]
            # (2.1): decomposable level sets
            # dec elements of A* = (A*+A*) cap A*
            Apos = [w for w in S.A if w > 0]
            Aset = set(S.A)
            dec = set()
            for u in Apos:
                for v in Apos:
                    if u+v in Aset and (u+v)>0:
                        dec.add(u+v)
            for k in range(1, q+1):
                Ak = set(i for i in range(m) if ell[i] == k and S.A[i] in dec)
                pred = set()
                for i in range(1, q+1):
                    for j in range(1, q+1):
                        for a in range(m):
                            if ell[a] != i: continue
                            for b in range(m):
                                if ell[b] != j: continue
                                x = a - m*eps[a]; y = b - m*eps[b]
                                kap = (x + y + rho)//m
                                if i + j + kap == k:
                                    z = x + y - kap*m
                                    r0 = z % m
                                    if z == r0 - m*eps[r0] and ell[r0] == k:
                                        pred.add(r0)
                assert pred == Ak, (S.A, k, Ak, pred)
    print(f"carry theorems (1.1),(1.2),(2.1) checked on {nS} semigroups genus<={G}: 0 failures (bad={bad})")

def invariants_check():
    tests = [
        ([26,34,47,72], None, dict(m=26,c=268,q=11,rho=18,n=4,L=133,d_q=26,p_q=0,W0=264,W=264)),
        ([32,49,52,53], 128, dict(m=32,c=128,q=4,rho=0,n=4,L=19,d_q=20,p_q=12,W0=-4,W=176)),
        ([405,481,482,486,506], 1772, dict(m=405,c=1772,q=5,rho=253,n=5,L=61,d_q=70,p_q=335,W0=208,W=18968)),
        ([61,86,87], 549, dict(m=61,c=549,q=9,rho=0,n=3,L=105,d_q=36,p_q=25,W0=-9,W=2391)),
    ]
    for gens, c, exp in tests:
        S = ns_from_gens_and_conductor(gens, c) if c else ns_from_gens(gens)
        got = dict(m=S.m,c=S.c,q=S.q,rho=S.rho,n=S.n,L=S.L_size,d_q=S.d_q,p_q=S.p_q,W0=S.W0,W=S.W)
        assert got == exp, (gens, got, exp)
        print("verified invariants", gens, c, got)
        if gens == [61,86,87]:
            print("  raw_alpha =", S.raw_alpha, "profile =", S.profile)
            ell, eps = levels_data(S)
            for j in range(1, S.q):
                Aj = sorted((i - S.m*eps[i]) % S.m for i in range(S.m) if ell[i] == j)
                print(f"  A_{j}^res =", Aj)

def check_q9_witness():
    S = ns_from_gens_and_conductor([61,86,87], 549)
    m, q, rho = S.m, S.q, S.rho
    ell, eps = levels_data(S)
    AL = {}
    for j in range(1, q):  # lower exact level residue sets
        AL[j] = sorted(i for i in range(m) if ell[i] == j)
    # verify listed sets
    listed = {1:[25,26], 2:[50,51,52], 4:[14,15,16,17], 5:[39,40,41,42,43],
              7:[3,4,5,6,7,8], 8:[28,29,30,31,32,33,34]}
    assert {k:v for k,v in AL.items() if v} == listed, ({k:v for k,v in AL.items() if v}, listed)
    nonempty = [1,2,4,5,7,8]
    # Kneser exact min mu(m,a,b) for prime 61 = min(m, a+b-1)
    def mu(m,a,b):
        best = None
        for h in range(1, m+1):
            if m % h: continue
            val = h*((a + h - 1)//h + (b + h - 1)//h - 1)
            if best is None or val < best: best = val
        return min(best, m)
    tight = 0; pairs = 0; bad = 0
    for x in range(len(nonempty)):
        for y in range(x, len(nonempty)):
            i, j = nonempty[x], nonempty[y]
            A, B = set(AL[i]), set(AL[j])
            ss = {(a+b) % m for a in A for b in B}
            pairs += 1
            if len(ss) == mu(m, len(A), len(B)): tight += 1
            else: bad += 1
    print(f"q=9 witness: exact-level Kneser tight pairs {tight}/{pairs} (bad {bad}); first open pair values")
    # Pollard check: sum_x min(r(x),t) >= t*min(m,a+b-t) ; count equalities over all pairs, t<=min(a,b)
    eq = 0; tot = 0; viol = 0
    for x in range(len(nonempty)):
        for y in range(x, len(nonempty)):
            i, j = nonempty[x], nonempty[y]
            A, B = set(AL[i]), set(AL[j])
            from collections import Counter
            cnt = Counter((a+b) % m for a in A for b in B)
            for t in range(1, min(len(A), len(B)) + 1):
                lhs = sum(min(c, t) for c in cnt.values())
                rhs = t * min(m, len(A) + len(B) - t)
                tot += 1
                if lhs == rhs: eq += 1
                if lhs < rhs: viol += 1
    print(f"q=9 witness: Pollard rows equality {eq}/{tot}, violations {viol}")
    # r-fold sumsets of A_1
    A1 = set(AL[1]); cur = set(A1)
    ok = True
    for r in range(1, 11):
        assert len(cur) == r + 1, (r, len(cur))
        cur = {(a+b) % m for a in cur for b in A1}
    print("q=9 witness: |rA_1|=r+1 verified for r=1..10 (A_1={25,26})")

def check_m26_example():
    S = ns_from_gens([26,34,47,72])
    m = S.m; ell, eps = levels_data(S)
    A2 = [i for i in range(m) if ell[i] == 2]
    ss = {(a+b) % m for a in A2 for b in A2}
    print("m=26 example: level-2 residue set =", A2, "sumset =", sorted(ss), "size", len(ss))

if __name__ == "__main__":
    check_carry_theorems(12)
    invariants_check()
    check_q9_witness()
    check_m26_example()

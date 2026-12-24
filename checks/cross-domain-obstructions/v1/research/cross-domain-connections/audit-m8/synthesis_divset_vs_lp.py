#!/usr/bin/env python3
"""Cross-domain synthesis: the infinite LP/Hilbert-Macaulay-feasible family of
Proposition 6.2 (results/topheavy-beyond-3.md) versus the graded-divset
relaxation (Eliahou 2024, Prop 3.4).

Facts (exact integer arithmetic):
(A) For rho=0 every numerical semigroup satisfies level superadditivity
    L(x+y) >= L(x)+L(y) where L(z)=q-delta(z) (equivalently
    delta(x)+delta(y) >= delta(x+y)+q). Checked exhaustively on all special
    semigroups of genus<=18.
(B) Formal signature of Prop 6.2: q in {4,5,6}, A>=4,
    alpha_0=1, alpha_1=A, alpha_2=0, alpha_j=C_{j-1} for 3<=j<=q,
    C_r=binom(A+r-1,r);  p_1=A+1, p_j=0 (j>=2), n=e=A+1, rho=0,
    m=binom(A+q-1,q-1)=sum_{d=0}^{q-1} binom(A+d-1,d).
(C) In any divset model with rho=0, variables are in level 1 (since all
    primitives lie in I_1); a degree-d monomial has level >= d. Since
    alpha_2=0, every degree-2 monomial has level exactly 3; then every
    degree-3 monomial has level>=4; every degree-4 monomial (product of two
    degree-2 divisors in X) has level>=6.
    q=5: no monomials of degree>=4; so |D(X)| <= binom(A+1,2)+binom(A+2,3)
         < C_2+C_3+C_4 = |A cap D| = m-A-1. Contradiction.
    q=6: no monomials of degree>=5; |D(X)| <= C_2+C_3+C_4
         < C_2+C_3+C_4+C_5 = m-A-1. Contradiction.
    Hence for q=5,6 the formal LP/Hilbert-feasible signature admits NO graded
    divset model (any number r<=A of variables).
    q=4: explicit abstract model: X = all monomials of degree<=3 in A
    variables, levels deg1->1, deg2->3, deg3->4; all level inequalities hold.
    The A=4 member is still non-realisable as a numerical semigroup
    (exact search in results/topheavy-beyond-3.md, 52,359 nodes).
"""
from math import comb
from genus_tree import enumerate_by_genus

def check_level_superadditivity(G=18):
    by, total = enumerate_by_genus(G, verbose=False)
    bad = 0
    cnt = 0
    for gg in range(G + 1):
        for S in by[gg]:
            if S.m == 1 or S.q == 0 or S.rho != 0:
                continue
            cnt += 1
            # test x,y in S cap [0, 2(c+m)) with x+y in S (always for x,y in S)
            vals = [x for x in range(0, S.c + S.m) if S.contains(x)]
            for x in vals:
                for y in vals:
                    if x == 0 or y == 0:
                        continue
                    # L(z) = q - delta(z) (delta formula valid for all z)
                    Lx = S.q - S.delta(x)
                    Ly = S.q - S.delta(y)
                    Lxy = S.q - S.delta(x + y)
                    if not (Lxy >= Lx + Ly):
                        bad += 1
                        print("superadditivity fail", S.A, x, y, Lx, Ly, Lxy)
                        if bad > 3: raise SystemExit
    print(f"special (rho=0) semigroups genus<={G}: {cnt}; level superadditivity violations: {bad}")

def check_formal_family():
    for q in (4, 5, 6):
        for A in (4, 5, 10, 20):
            C = {r: comb(A + r - 1, r) for r in range(1, q)}
            alpha = [0] * (q + 1)
            alpha[0] = 1; alpha[1] = A; alpha[2] = 0
            for j in range(3, q + 1):
                alpha[j] = C[j - 1]
            m = comb(A + q - 1, q - 1)
            assert m == sum(alpha), (q, A, m, alpha)
            D = m - A - 1
            assert D == sum(alpha[3:])
            if q == 5:
                cap = comb(A + 1, 2) + comb(A + 2, 3)
                assert cap < D
                print(f"q=5,A={A}: m={m}, D=m-A-1={D}, deg<=3 capacity={cap} < D -> no divset model")
            elif q == 6:
                cap = comb(A + 1, 2) + comb(A + 2, 3) + comb(A + 3, 4)
                assert cap < D
                print(f"q=6,A={A}: m={m}, D={D}, deg<=4 capacity={cap} < D -> no divset model")
            else:
                print(f"q=4,A={A}: m={m}, D={D}, full simplex deg<=3 exists (abstract graded divset model)")

def check_q4_model():
    # verify abstract graded divset model for q=4, any A (sample A)
    for A in (4, 5, 10):
        # X exponent vectors degree <=3
        X = set()
        def gen(prefix, left):
            if len(prefix) == A:
                X.add(tuple(prefix)); return
            for a in range(left + 1):
                gen(prefix + [a], left - a)
        gen([], 3)
        # counts by degree
        deg = {}
        for v in X:
            deg.setdefault(sum(v), 0)
            deg[sum(v)] += 1
        assert deg == {0:1, 1:A, 2:comb(A+1,2), 3:comb(A+2,3)}, deg
        # levels: deg1 -> 1, deg2 -> 3, deg3 -> 4 (q=4)
        lev = {1:1, 2:3, 3:4}
        # check superadditivity + upper bound L(uv) <= L(u)+L(v)+1 for products in X
        allv = list(X)
        for u in allv:
            for v in allv:
                w = tuple(u[i]+v[i] for i in range(A))
                if sum(u) == 0 or sum(v) == 0: continue
                if w in X:
                    lu, lv, lw = lev[sum(u)], lev[sum(v)], lev[sum(w)]
                    assert lw >= lu + lv and lw <= lu + lv + 1, (A,u,v,lu,lv,lw)
        print(f"q=4,A={A}: abstract graded divset model verified (|X|={len(X)}, deg counts={deg})")

if __name__ == "__main__":
    check_level_superadditivity(18)
    check_formal_family()
    check_q4_model()

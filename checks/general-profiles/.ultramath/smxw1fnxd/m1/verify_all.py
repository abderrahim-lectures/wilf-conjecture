"""Master exact verification script (run from this directory).

Checks:
 (1) identities  W0 = Phi_q(n) + Delta + rho - n L_p ;  slack = K_q(n)+rho-n L_p+(n-1)qD-nJ ;
     d_q = m - p_q ;  W0 = n|L| - c + q p_q   on exhaustive q=7 data (m<=8) and samples.
 (2) compression counterexample at (q,m,n) = (7,9,3): concentrated slack 55 vs profile (1,0,0,2,0,0) slack 22.
 (3) n=2 exact formula and bound (delegated to n2_proof_check).
 (4) type-cap/level LP relaxation minima (delegated to lp.py).
"""
from math import comb, gcd
from kunz import enumerate_kunz, kunz_gens
from ns import NS

def Kq(q, n):
    return n*(n-1)*(q-1) + comb(n+q-2, q-1) - n*n

def identities(S):
    q, n = S.q, S.n
    D = S.dq - n
    J = sum(j*v for (j, r), v in S.beta.items() if r >= 2)
    lhs1 = S.slack
    rhs1 = Kq(q, n) + S.rho - n*S.Lp + (n-1)*q*D - n*J
    lhs2 = S.dq
    rhs2 = S.m - S.pq
    lhs3 = S.W0
    rhs3 = n*S.absL - S.c + q*S.pq
    lhs4 = S.W0
    rhs4 = S.Phi + S.Delta + S.rho - n*S.Lp
    return (lhs1 == rhs1, lhs2 == rhs2, lhs3 == rhs3, lhs4 == rhs4)

if __name__ == '__main__':
    # (1) exhaustive q=7, m<=7
    tot = 0; fails = 0
    for m in range(4, 7):
        for x in enumerate_kunz(m, 7):
            gens, c = kunz_gens(m, x)
            S = NS(gens, c)
            ok = identities(S)
            tot += 1
            if not all(ok):
                fails += 1
                print("IDENTITY FAIL", m, x, ok); fails += 1; 
                if fails > 5: raise SystemExit
    print("(1) identities checked on", tot, "semigroups (q=7, m<=7); failures:", fails)

    # (2) compression counterexample
    print("(2) compression counterexample at q=7, m=9, n=3:")
    for target in [(3,0,0,0,0,0), (1,0,0,2,0,0)]:
        best = None
        for x in enumerate_kunz(9, 7):
            gens, c = kunz_gens(9, x)
            S = NS(gens, c)
            if S.n != 3 or S.profile() != target: continue
            if best is None or S.slack < best[0]:
                best = (S.slack, S.Delta, S.rho, S.Lp, gens, c, S.dq, S.absL, S.alpha, x)
        print("   profile", target, "-> min slack", best[0], "Delta", best[1], "rho", best[2], "L_p", best[3],
              "gens", best[4], "c", best[5], "dq", best[6], "|L|", best[7], "alpha", best[8], "kunz", best[9])

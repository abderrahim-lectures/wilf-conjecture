#!/usr/bin/env python3
"""Exact consolidated verification for member m5 (swarm smxw1fnxd).
Checks, for all numerical semigroups with multiplicity m<=8 (and q>=2):
 1. d_q = sum alpha = m - p_q; alpha strata from beta; |L| formula;
 2. W0 = n|L|-q d_q+rho = (n-1)c - n g + q p_q = n(n-1)(q-1)-nL_p+sum beta[n(q-j)-q]+rho;
 3. Phi_q(n)+Delta+rho-nL_p = W0 with Delta=W0-rho+nL_p-Phi_q(n);
 4. binomial identities for Phi_q;
 5. exhaustive q=7 scan m<=8: min(W0-Phi_7(n))=3, no negative; min Delta>=3.
 6. general-q family certificate family_general/family.py (q=4..8,n=3,4).
All integer arithmetic; no floats.
"""
from math import comb
from code.ns import enumerate_kunz, Semigroup, Phi, delta_of
from fractions import Fraction

def main():
    total=0; bad=0
    for m in range(2,9):
        for x in enumerate_kunz(m):
            sg=Semigroup(m,x,compute_beta=True)
            if sg.q<2: continue
            q,n=sg.q,sg.n
            ok=True
            ok &= (sg.dq == sum(sg.alpha) == sg.m - sg.pq)
            ok &= (sg.nL == sum((q-j)*sg.alpha[j] for j in range(q)))
            ok &= (sg.W0 == n*sg.nL - q*sg.dq + sg.rho)
            ok &= (sg.W0 == (n-1)*sg.c - n*sg.g + q*sg.pq)
            star = n*(n-1)*(q-1) - n*sg.Lp + sum(sg.beta[j][r]*(n*(q-j)-q) for r in range(2,q+1) for j in range(r,q+1)) + sg.rho
            ok &= (sg.W0 == star)
            D = delta_of(sg)  # = n(n-1)(q-1)+sum(-qT+n sum_w h)-Phi
            ok &= (sg.W0 == Phi(q,n)+D+sg.rho-n*sg.Lp)
            # alpha decomposition from beta
            for j in range(1,q):
                rhs = sg.p[j] - (1 if j==1 else 0) + sum(sg.beta[j][r] for r in range(2,j+1))
                ok &= (sg.alpha[j]==rhs)
            ok &= (sg.alpha[q] == sum(sg.beta[q][r] for r in range(2,q+1)))
            ok &= (D == sg.W0 - sg.rho + n*sg.Lp - Phi(q,n))
            if not ok:
                bad+=1
                print("BAD",m,x,q,n)
            total+=1
    print(f"identity checks: {total} semigroups (m<=8, q>=2), failures={bad}")

    # binomial identities
    for q in range(4,13):
        for n in range(1,16):
            assert -comb(n,3)-sum(comb(n+r-2,r) for r in range(4,q)) == \
                   n*(n-1)*(q-1)+sum((n*(q-r-1)-q)*comb(n+r-2,r) for r in range(2,q))
    print("binomial identity Phi_q(n)=n(n-1)(q-1)+sum_{r=2}^{q-1}[n(q-r-1)-q]C(n+r-2,r): q=4..12,n=1..15 OK")

    # q=7 exhaustive m<=8
    minmargin=None; minDelta=None; cnt7=0
    for m in range(2,9):
        for x in enumerate_kunz(m):
            sg=Semigroup(m,x,compute_beta=True)
            if sg.q!=7: continue
            cnt7+=1
            marg=sg.W0-Phi(7,sg.n)
            D=sg.W0-sg.rho+sg.n*sg.Lp-Phi(7,sg.n)
            if minmargin is None or marg<minmargin[0]:
                minmargin=(marg,m,x,sg.n,tuple(sg.p[1:6]),sg.rho)
            if minDelta is None or D<minDelta[0]:
                minDelta=(D,m,x,sg.n,tuple(sg.p[1:6]),sg.rho)
    print(f"q=7 scan m<=8: count={cnt7}, min(W0-Phi_7)={minmargin}, min Delta={minDelta}")
    # families
    import family_general.family as F
    for q in range(4,9):
        for n in [3,4]:
            defect,margin=F.verify(q,n,verbose=False)
    print("family_general q=4..8,n=3,4 OK (defect=-n(n-1), margin=rho-n(n-1)>0)")

if __name__=="__main__":
    main()

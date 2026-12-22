#!/usr/bin/env python3
"""Exact verification of the general-profile conductor-truncation identities.
For S depth q>=2 with m,c,rho and T=(S cap [0,c-m)) U [c-m,inf), T has same
m,rho, depth q-1, profile (p_1,...,p_{q-2}), n'=n-p_{q-1}, D'=D-alpha_q,
J'=J-q alpha_q, Lp'=Lp-(q-2)p_{q-1}.  All identities checked on all q=4..7
semigroups with m<=6 (Kunz enumeration), exact integers.
"""
import verify_identities as V
from math import comb

def Phi(q,n): return n*n-comb(n+q-2,q-1)

def trunc_invariants(m,rho,q,P,X):
    c=q*m-rho; cT=c-m; qT=q-1
    def inS(v): return v>=0 and v>=X[v%m]
    wT=[X[r] if X[r]<cT else cT+((r-cT)%m) for r in range(m)]
    PT=[m]
    for r in range(1,m):
        w=wT[r]; dec=False
        for a in range(1,m):
            b=(r-a)%m
            if b==0: continue
            if wT[a]+wT[b]==w: dec=True; break
        if not dec: PT.append(w)
    PT=sorted(set(PT))
    res=V.check_identities(m,rho,qT,PT,wT)
    return res

if __name__=='__main__':
    total=0; q7=0
    for m in range(3,7):
        for k in V.gen_kunz(m,7):
            inv=V.kunz_invariants(m,list(k))
            if not inv: continue
            mm,rho,q,P,X=inv
            if q<4 or q>7: continue
            resS=V.check_identities(mm,rho,q,P,X)
            resT=trunc_invariants(mm,rho,q,P,X)
            assert resT['q']==q-1
            assert resT['n']==resS['n']-resS['p'][-1], (resS['p'],resT['n'])
            # D'=D-alpha_q, J'=J-q alpha_q
            aq=resS['alpha'][q]
            assert resT['D']==resS['D']-aq
            assert resT['J']==resS['J']-q*aq
            # Lp'=Lp-(q-2)p_{q-1}
            ptop=resS['p'][-1]
            assert resT['Lp']==resS['Lp']-(q-2)*ptop
            # gap difference exact computed both ways
            gS=resS['gap']; gT=resT['gap']
            n=resS['n']; nt=resT['n']
            # verify W0(S)-W0(T) = n|L|-q d_q+rho - (nt|LT|-(q-1)dT+rho)
            check=(resS['W0']-resT['W0'])==n*resS['Llen']-q*resS['d_q']-nt*resT['Llen']+(q-1)*resT['d_q']
            assert check
            total+=1
            if q==7: q7+=1
    print(f"truncation identities passed on {total} semigroups (q=4..7, m<=6); q=7 cases: {q7}")

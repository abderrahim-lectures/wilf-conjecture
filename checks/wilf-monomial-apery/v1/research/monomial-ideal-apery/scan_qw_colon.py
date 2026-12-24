#!/usr/bin/env python3
"""Scan small-genus numerical semigroups for the naive S4 Lemma 4.8 transport to
Q_w in its semigroup-ring presentation.  Records first exact obstructions."""
import sys, os, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mia_lib import *
from explore_qw_colon import QApery

def inspect(S, w, b, D=None):
    QA = QApery(S, w, maxdeg=D)
    Q = QA.I_gens
    Iyb = QA.colon_var(Q, b)
    I2yb = QA.colon_var(QA.I2_gens, b)
    Iy2 = QA.ideal_product(Iyb, Iyb)
    I_Iyb = QA.ideal_product(Q, Iyb)
    eq_prod = (set(I2yb) == set(I_Iyb))
    subset = all(QA.divisible_by_gens(nu, r, Iy2) for nu, r in I2yb)
    # R/(I+(y)) monomials not killed by I and not divisible by y
    lhs = 0
    maxdeg_basis = 0
    for r in range(QA.D + 1):
        for nu in QA.tilde[r]:
            if QA.killed_I(nu, r): continue
            if r >= 1 and (nu - b) in QA.tilde[r - 1]: continue
            lhs += 1; maxdeg_basis = max(maxdeg_basis, r)
    rhs = None; maxdeg_rhs = None
    if subset:
        rhs = 0; maxdeg_rhs = 0
        for r in range(QA.D + 1):
            for nu in QA.tilde[r]:
                if QA.divisible_by_gens(nu, r, Iy2) and not QA.divisible_by_gens(nu, r, I2yb):
                    rhs += 1; maxdeg_rhs = max(maxdeg_rhs, r)
    return dict(w=w, b=b, eq_prod=eq_prod, subset=subset, lhs=lhs, rhs=rhs,
                holds=(rhs is not None and lhs <= rhs),
                maxdeg_lhs=maxdeg_basis, maxdeg_rhs=maxdeg_rhs,
                hilbert=QA.hilbert(Q))

def main():
    t0=time.time()
    levels, counts = enumerate_numerical_semigroups_by_genus(9)
    tot_cases=0; eq_fail=[]; subset_fail=[]; ineq_fail=[]; holds=0
    first_fail=None
    for g in range(1, 10):
        for gaps in levels[g]:
            S = semigroup_from_gaps(gaps)
            if S['n'] < 2: continue
            A = sorted(set(S['P']) & set(range(S['c'])))
            B = [x for x in A if x != S['m']]
            for w in range(1, S['q'] + 1):
                QA = QApery(S, w, maxdeg=2*S['q']+6)
                Q=QA.I_gens
                for b in B:
                    tot_cases += 1
                    Iyb=QA.colon_var(Q,b); I2yb=QA.colon_var(QA.I2_gens,b)
                    Iy2=QA.ideal_product(Iyb,Iyb)
                    eq_prod=(set(I2yb)==set(QA.ideal_product(Q,Iyb)))
                    subset=all(QA.divisible_by_gens(nu,r,Iy2) for nu,r in I2yb)
                    if not eq_prod:
                        eq_fail.append((g, gaps, S['m'],S['c'],S['q'],S['n'],w,b))
                        if first_fail is None: first_fail=(g,gaps,S['m'],S['q'],S['n'],w,b)
                    if not subset:
                        subset_fail.append((g, gaps, S['m'],S['c'],S['q'],S['n'],w,b))
                    if subset:
                        # compute lhs/rhs
                        lhs=0
                        for r in range(QA.D+1):
                            for nu in QA.tilde[r]:
                                if QA.killed_I(nu,r): continue
                                if r>=1 and (nu-b) in QA.tilde[r-1]: continue
                                lhs+=1
                        rhs=0
                        for r in range(QA.D+1):
                            for nu in QA.tilde[r]:
                                if QA.divisible_by_gens(nu,r,Iy2) and not QA.divisible_by_gens(nu,r,I2yb): rhs+=1
                        if lhs<=rhs: holds+=1
                        else: ineq_fail.append((g,gaps,S['m'],S['q'],S['n'],w,b,lhs,rhs))
                    else:
                        holds+=1
            # stop after genus 6 for speed if first witness found? keep going maybe
    print('cases',tot_cases,'eq_fail',len(eq_fail),'subset_fail',len(subset_fail),
          'ineq_fail',len(ineq_fail),'holds',holds,'time',round(time.time()-t0,1))
    print('first_fail', first_fail)
    if eq_fail:
        g,gaps,m,c,q,n,w,b=eq_fail[0]
        S=semigroup_from_gaps(gaps)
        print('FIRST', {k:S[k] for k in ('m','c','q','rho','e','ell','n','pj','alpha','alpha' if False else 'dq','W0','W')})
        print('P',S['P'],'B',[x for x in sorted(set(S['P'])&set(range(S['c']))) if x!=S['m']])
        print(inspect(S,w,b))

if __name__=='__main__':
    main()

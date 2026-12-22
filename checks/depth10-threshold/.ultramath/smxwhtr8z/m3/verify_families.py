#!/usr/bin/env python3
"""Exact verification of the two infinite families of B3/matching failures.
Family F1: m=20, q>=26, Delta=q+22, lambda=(q-2,3,3,3,2,2,2,2,2,1,1,1,1,1).
Family F2: m=21, q>=26, Delta=q+25, lambda=(q-2,3,3,3,3,2,2,2,2,2,1,1,1,1,1).
All arithmetic is exact integer."""
from fractions import Fraction

def feas(a,b,c,q,selfpair=False):
    # generic feasibility of a pair (a,b) with target c in the m5/B3 sense
    eta=a+b-c-q
    if eta not in (-1,0,1): return False
    deltas=lambda d: (0,) if d==q-1 else (0,1)
    for da in deltas(a):
        dbs=(da,) if (selfpair and da in deltas(b)) else (() if selfpair else deltas(b))
        for db in dbs:
            for dc in deltas(c):
                for eps in (0,1):
                    if eta != eps+dc-da-db: continue
                    if eps==0 and da+db>=1 and dc!=1: continue
                    if eps==1 and not(da==1 and db==1) and dc!=0: continue
                    return True
    return False

def check_family(name,q,m,big,small,claimed_matching,floor_upper):
    lam=[big]+list(small)
    lam.sort(reverse=True)
    h=len(lam); z=m-1-h
    Delta=sum(lam)
    assert h<=m-2, (name,q,'h too large')
    assert Delta<=2*q-1, (name,q,'Delta too large')
    assert big==q-2
    # explicit matching of size claimed_matching:
    # pairs (big,b) -> target c=b-1 (so c=0,1,2 for b=1,2,3), feasible since
    # big + b - (b-1) = q-1 (eta=-1).
    from collections import Counter
    cnt=Counter(small)
    mapping={1:0,2:1,3:2}
    need=Counter()
    for b in small:
        c=mapping[b]
        assert feas(big,b,c,q,False), (name,q,'pair infeasible',big,b,c)
        need[c]+=1
    for c,k in need.items():
        cap = z if c==0 else cnt[c]
        assert k<=cap, (name,q,'target cap fail',c,k,cap)
    assert sum(need.values())==claimed_matching, (name,q,need)
    # floor upper bound
    fl=(m*Delta)//(q+Delta)
    assert fl<=floor_upper, (name,q,fl,floor_upper)
    assert claimed_matching>fl, (name,q,'not a failure',claimed_matching,fl)
    return fl

def main():
    for q in range(26,2001):
        # F1
        check_family('F1',q,20,q-2,[3,3,3,2,2,2,2,2,1,1,1,1,1],13,12)
        # F2
        check_family('F2',q,21,q-2,[3,3,3,3,2,2,2,2,2,1,1,1,1,1],14,13)
        # algebraic floor bounds
        assert Fraction(20*(q+22),2*q+22) < 13
        assert Fraction(21*(q+25),2*q+25) < 14
    print('families F1,F2 verified for all q=26..2000 and algebraically for all q>=26')
    # print first few floors
    for q in [26,27,30,40,100,1000]:
        print('q',q,'F1 floor',20*(q+22)//(2*q+22),'F2 floor',21*(q+25)//(2*q+25))

if __name__=='__main__':
    main()

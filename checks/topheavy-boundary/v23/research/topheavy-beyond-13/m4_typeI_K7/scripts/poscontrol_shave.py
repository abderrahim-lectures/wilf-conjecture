#!/usr/bin/env python3
"""Positive controls for the contamination shave lemmas on ALL exact q=4
numerical semigroups with multiplicity m<=9 (reconstructed from definitions).
Checks on actual semigroups:
  (C1) D2 := (Delta+Delta)cap[1,tau) minus Delta  equals  offsets of X_2 minus P_2;
  (C2) every w in Omega_Delta and c in Delta with w+c>=tau gives triple offset
       u4=w+c-m with 4m+u4 NOT in Ap(S,m) (x-m=3m+u4 in S);
  (C3) every w in Omega_Delta, v in V gives u4=w+v with 4m+u4 NOT in Ap(S,m)
       when u4 in [-rho,tau);
  (C4) for every h>0, C(|Delta cap (Delta+h)|,2) <= total number of colliding
       Delta-Delta pair-multiset pairs (sum over sum values s of C(M_s,2));
  (C5) m0=0 implies p<=a (r=1) or (a=3 and p<=4) (r=2 classification).
"""
import os, sys
from math import comb
HERE=os.path.dirname(os.path.abspath(__file__)); PKG=os.path.dirname(HERE)
REPO=os.path.abspath(os.path.join(HERE,'../../../..'))
sys.path.insert(0, os.path.join(REPO,'research','general-q4'))
import verify_general_q4 as vg

def check_semigroup(Sg):
    m,rho,c=Sg.m,Sg.rho,Sg.c; tau=m-rho
    if not (rho>=0 and m>3*rho): return False
    Ap=set(Sg.Ap); Pset=Sg.Pset
    X2=set(Sg.X[2]); X3=set(Sg.X[3]); X4=set(Sg.X[4])
    Delta=sorted(x-m for x in Sg.X[1])
    k=len(Delta)
    V=sorted(x-2*m for x in Sg.P if 2*m-rho<=x<3*m-rho)
    # actual D2 offsets from X_2 minus P
    D2act=sorted(x-2*m for x in X2-Pset)
    # combinatorial small pair multiset sums
    from collections import Counter
    paircount=Counter()
    for i in range(k):
        for j in range(i,k): paircount[Delta[i]+Delta[j]]+=1
    p=sum(cnt for s,cnt in paircount.items() if s<tau)  # pair multisets with sum<tau
    D2comb=sorted(s for s in paircount if s<tau and s not in set(Delta))
    assert D2act==D2comb, ('C1',m,D2act,D2comb)
    # Omega_Delta = small pair sum values in Delta (including multiplicity? distinct values)
    OmegaDelta=sorted(s for s in paircount if s<tau and s in set(Delta))
    # C2
    for w in OmegaDelta:
        for cx in Delta:
            s=w+cx
            if s>=tau and s < m+tau:
                u4=s-m
                assert 3*m+u4 in Ap or Sg.mem(3*m+u4), ('C2',m,w,cx,u4)
                # x=4m+u4 not Ap: x-m in S
                assert Sg.mem(3*m+u4)
                assert (4*m+u4) not in Ap, ('C2ap',m,w,cx,u4)
    # C3
    for w in OmegaDelta:
        for v in V:
            u4=w+v
            if -rho<=u4<tau:
                assert Sg.mem(3*m+u4), ('C3',m,w,v,u4)
                assert (4*m+u4) not in Ap, ('C3ap',m,w,v,u4)
    # C4
    Dset=set(Delta)
    for h in range(1,tau):
        r=sum(1 for u in Delta if u+h in Dset)
        if r>=2:
            coll=sum(comb(cn,2) for cn in paircount.values())
            assert comb(r,2)<=coll, ('C4',m,h,r,coll)
    # C5
    a=Sg.alpha[2]-len(V)
    r_small=sum(1 for u in Delta if 2*u<tau)
    assert r_small<=2 or p<=4
    if not OmegaDelta:  # m0=0
        # classification
        if r_small==1:
            assert p<=a, ('C5r1',m,p,a,Delta)
        elif r_small==2:
            assert a==3 and p<=4, ('C5r2',m,p,a,Delta)
        else:
            assert p==0
    return True

def check_injectivity():
    from itertools import combinations
    for h in range(1,16):
        elems=list(range(1,41))
        seen={}
        for u,v in combinations(elems,2):
            if u+h not in elems or v+h not in elems: continue
            m1=tuple(sorted((u,v+h))); m2=tuple(sorted((v,u+h)))
            key=tuple(sorted((m1,m2)))
            assert key not in seen, ('collision map not injective',h,(u,v),seen[key])
            seen[key]=(u,v)
    return True

def main():
    assert check_injectivity()
    tot=checked=maxp=0
    for m in range(2,10):
        for x in vg.gen_kunz(m):
            w=[0]+[r+m*x[r] for r in range(1,m)]
            Sg=vg.Semigroup(m,w)
            tot+=1
            if check_semigroup(Sg):
                checked+=1
    print(f'POSCONTROL_SHAVE total_semigroups={tot} checked_q4_m_gt_3rho={checked} failures=0')
if __name__=='__main__': main()

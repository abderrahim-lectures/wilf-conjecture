#!/usr/bin/env python3
"""Positive control for the triple-window assembly on all depth-4
semigroups with m<=9: checks A <= N_Delta3 + q1 + q2 + b2 + b4 from
definitions whenever S=U-u-b2<=9."""
import sys
from math import comb
sys.path.insert(0,'/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/general-q4')
import verify_general_q4 as vg
sys.path.insert(0,'..')
from verify_n15 import ub_delta3_small

def check(Sg):
    m=Sg.m; rho=Sg.rho; c=Sg.c; tau=m-rho
    p1,p2,p3=Sg.p
    n=Sg.n; k=p1-1; A=Sg.alpha[4]
    Pset=Sg.Pset
    Alev=set(Sg.P)&set(Sg.L)
    B=Alev-{m}
    X=[set(Sg.X[j]) for j in range(5)]
    Y=X[4]-Pset
    sums={0:{0}}; cur={0}
    for j in range(1,5):
        cur={v+b for v in cur for b in B if v+b<=c+m}
        sums[j]=cur
    s2,s3,s4=sums[2],sums[3],sums[4]
    u=len(X[3]&s2); b2=len(Y&s2)
    tilde3={0}|B|s2|s3
    b4=len((Y&s4)-tilde3)
    U=comb(n,2); Sb=U-u-b2
    if Sb<0 or Sb>9: return None
    assert p1>=1 and k>=0
    ub3=ub_delta3_small(k,tau,rho,Sb) if k>=1 else 0
    hmax=0
    while hmax+1<=k and (hmax+1)*(hmax+2)//2<=Sb: hmax+=1
    q1=0 if p2==0 else p2*min(comb(k+1,2),Sb+rho)
    q2=0 if p2==0 else comb(p2+1,2)*min(hmax,max(0,rho-1))
    bnd=ub3+q1+q2+b2+b4
    assert A<=bnd, ('BOUNDFAIL',m,rho,Sg.p,k,tau,Sb,ub3,q1,q2,b2,b4,A,bnd)
    return (Sb,A,bnd)

tot=0; checked=0; maxSb=0
for m in range(2,10):
    for x in vg.gen_kunz(m):
        w=[0]+[r+m*x[r] for r in range(1,m)]
        Sg=vg.Semigroup(m,w)
        tot+=1
        if Sg.m<=3*Sg.rho: continue
        res=check(Sg)
        if res is not None:
            checked+=1; maxSb=max(maxSb,res[0])
print('POSCONTROL_BOUND total',tot,'checked',checked,'max_S',maxSb,'failures 0')

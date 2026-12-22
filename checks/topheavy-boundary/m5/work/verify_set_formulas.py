#!/usr/bin/env python3
"""Exact verification that the carry-corrected set formulas for alpha2,alpha3,alpha4
agree with the level-based definition on random concentrated depth-4 semigroups."""
import random
from itertools import combinations_with_replacement as cwr

def lev_eval(m,rho,Delta):
    K=len(Delta)
    lev=[99]*m; lev[rho%m]=0
    for t in range(1,5):
        for idxs in cwr(range(K),t):
            s=sum(Delta[i] for i in idxs); j=t+(s+rho)//m
            if j<=4:
                idx=(s+rho)%m
                if j<lev[idx]: lev[idx]=j
    cond=lev[m-1]>3
    a2=sum(1 for x in lev if x==2); a3=sum(1 for x in lev if x==3); a4=sum(1 for x in lev if x==4)
    p4=sum(1 for x in lev if x>4)
    return cond,a2,a3,a4,p4

def sets_eval(m,rho,Delta):
    K=len(Delta); tau=m-rho; T=2*m-rho
    D=[set() for _ in range(5)]; D[0]={0}; D[1]=set(Delta)
    for t in range(2,5):
        D[t]=set(sum(Delta[i] for i in idx) for idx in cwr(range(K),t))
    D2,D3,D4=D[2],D[3],D[4]; Dset=D[1]
    Dlow2={s for s in D2 if s<tau}
    a2=len({s for s in D2 if s<tau and s not in Dset})
    badU={m+t for t in ({0}|Dset|Dlow2)}
    Uvals={s for s in D2 if tau<=s<T and s not in badU}
    U=len(Uvals)
    Vraw={s for s in D3 if 0<s<tau and s not in Dset and s not in Dlow2}
    o=sum(1 for s in Vraw if (m+s) in D2)
    a3=U+len(Vraw)-o
    low3={s for s in D3 if 0<s<tau}
    Q4={s for s in D4 if 0<s<tau and s not in Dset and s not in Dlow2 and s not in low3 and (m+s) not in D2}
    badW={m+t for t in ({0}|Dset|Dlow2|low3)}
    Wvals={s for s in D3 if tau<=s<T and s not in D2 and s not in badW}
    q=sum(1 for s in Q4 if (m+s) in Wvals)
    a4=len(Wvals)+len(Q4)-q
    return a2,a3,a4,U,len(Vraw),len(Wvals),o,len(Q4),q

random.seed(20261222)
ntest=0
for it in range(1500):
    K=random.choice([2,3,4,5,6])
    m=random.randint(K+1,80)
    rho=random.randint(0,m-2)
    tau=m-rho
    if tau-1<K: continue
    Delta=sorted(random.sample(range(1,tau),K))
    cond,a2,a3,a4,p4=lev_eval(m,rho,Delta)
    sa2,sa3,sa4,U,V,W,o,q4,q=sets_eval(m,rho,Delta)
    assert (a2,a3,a4)==(sa2,sa3,sa4),(m,rho,Delta,(a2,a3,a4),(sa2,sa3,sa4))
    ntest+=1
print(f"CARRY-CORRECTED SET FORMULAS MATCH LEVEL DEFINITION ON {ntest} RANDOM SEMIGROUPS")
print("ALL SET-FORMULA CHECKS PASSED")

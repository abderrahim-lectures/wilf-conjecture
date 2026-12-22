from functools import lru_cache
from itertools import combinations
from math import comb
@lru_cache(None)
def fmax_offsets(rho,z2,z1):
    if z2<0 or z1<0 or z2+z1>rho: return -1
    h=z2+z1
    if h==0: return 0
    S=list(range(rho-h,rho)); best=-1
    for U in combinations(S,z2):
        Us=set(U); V=[x for x in S if x not in Us]
        cnt=sum(1 for u in U for v in V if u+v>=rho-1)
        if cnt>best: best=cnt
    return best
@lru_cache(None)
def gmax_offsets(rho,z):
    if z<=0: return 0
    base=rho-z
    return sum(1 for a in range(z) for b in range(a,z) if base+a+base+b>=rho-1)
@lru_cache(None)
def minC5_offsets(rstar,k):
    if k<=1: return 0
    return sum(1 for a in range(1,k+1) for b in range(a,k+1) if a+b>rstar)
@lru_cache(None)
def refined_bound(a3,a2,a1,m,rho):
    rstar=m-1-rho
    P22=a2*(a2+1)//2; P33=a3*(a3+1)//2
    n0=m-1-(a3+a2+a1)
    A0=a3*a1+a3*a2; A1=a3*a2+P33; A2=P33
    best=0
    for z2 in range(min(a2,rho)+1):
        if a2-z2>rstar-1: continue
        mc5=minC5_offsets(rstar,a2-z2)
        gz=gmax_offsets(rho,z2)
        for z1 in range(min(a1,rho-z2)+1):
            f=fmax_offsets(rho,z2,z1)
            if f<0: continue
            for c22 in range(gz+1):
                P1=c22+A1; P0=P22-c22-mc5+f+A0
                v=min(a1,P1)+min(a2,A2)+min(n0,P0)
                if v>best: best=v
    return min(best,n0+a1+a2)

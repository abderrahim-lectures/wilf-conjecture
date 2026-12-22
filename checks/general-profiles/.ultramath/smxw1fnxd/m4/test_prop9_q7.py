from functools import lru_cache
from math import comb

def partitions(n, maxpart=None):
    if maxpart is None or maxpart>n: maxpart=n
    if n==0: yield (); return
    for first in range(maxpart,0,-1):
        for rest in partitions(n-first, first):
            yield (first,)+rest

def P_t(Delta,t, cache={}):
    key=(Delta,t)
    if key in cache: return cache[key]
    best=0; bestp=None
    for p in partitions(Delta):
        cnt=0
        L=len(p)
        for i in range(L):
            for j in range(i+1,L):
                if p[i]+p[j]>=t: cnt+=1
        if cnt>best: best=cnt; bestp=p
    cache[key]=best
    return best

q=7
print("Delta P5 n_plus1 inequality_min")
worst=(10**18,None)
for Delta in range(0,35):
    D=P_t(Delta,5)
    for n in range(1,Delta+2):
        # sufficient bound rho=0
        val=n*Delta-7*D - n*n + comb(n+5,6)
        if val<worst[0]: worst=(val,(Delta,n,D))
    if Delta<=15 or Delta%5==0:
        print(Delta,D, worst)
print("worst",worst)

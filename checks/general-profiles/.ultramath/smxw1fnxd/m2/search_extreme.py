from math import comb
from itertools import combinations_with_replacement
from functools import lru_cache

def Phi(q,n):
    return n*n - comb(n+q-2, q-1)

def multiset_counts_profile(counts, q):
    # counts[e] number of B elements with excess e=u-1, e=0..q-2
    # returns dict (r,s)->number of multisets size r, total excess s
    # s = sum e_i; u_i+1 = e_i+2; sum v = 2r+s? Wait v=u+1=e+2, sum v=2r+s.
    from collections import defaultdict
    dp={(0,0):1}
    for e,c in enumerate(counts):
        if c==0: continue
        nd=defaultdict(int)
        for (r,s),v in dp.items():
            for k in range(0, q+1):
                if r+k>q+2: break
                if k>0 and c==0: break
                ways=comb(c+k-1,k) if k>0 else 1
                if ways==0: continue
                nd[(r+k,s+e*k)] += v*ways
        dp=nd
    return dp

def bound_alpha0(counts,q,n):
    # theta->1, alpha->0+: level t = sum v -1 = 2r+s-1, v=u+1=e+2
    Lp=sum(e*c for e,c in enumerate(counts))
    dp=multiset_counts_profile(counts,q)
    tot=n*(n-1)*(q-1) - n*Lp
    for (r,s),cnt in dp.items():
        if r<2: continue
        t=2*r+s-1
        if 1<=t<=q:
            w=n*(q-t)-q
            tot += cnt*w
    return tot

def search(q, maxn=10):
    best=(10**18,None)
    # enumerate counts of B elements excess e=0..q-2, sum = n-1
    def rec(e, rem, counts):
        nonlocal best
        if e==q-1:
            if rem!=0: return
            n=sum(counts)+1
            val=bound_alpha0(counts,q,n)
            slack=val - Phi(q,n)
            if slack<best[0]:
                best=(slack,(tuple(counts),n,val,Phi(q,n)))
            return
        for k in range(rem+1):
            counts.append(k); rec(e+1, rem-k, counts); counts.pop()
    for n in range(2,maxn+1):
        rec(0,n-1,[])
        print(f'q={q} n={n} best slack={best[0]} data={best[1]}')
    return best

if __name__=='__main__':
    for q in [7,8]:
        print('=== q',q)
        print(search(q,8))

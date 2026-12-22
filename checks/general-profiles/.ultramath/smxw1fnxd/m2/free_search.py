import random, math
from math import comb, floor
from itertools import combinations_with_replacement

def Phi(q,n): return n*n - comb(n+q-2,q-1)

def gen_multisets(nB, maxr):
    # yield tuples of indices nondecreasing length r
    for r in range(2,maxr+1):
        for tup in combinations_with_replacement(range(nB), r):
            yield tup

def eval_model(q, n, levels, alpha, thetas, multisets_cache=None):
    # levels: list length nB=n-1, thetas list
    Lp=sum(u-1 for u in levels)
    tot = n*(n-1)*(q-1) - n*Lp
    # W0-rho
    for tup in gen_multisets(len(levels), q):
        S=sum(levels[i] for i in tup)
        r=len(tup)
        val=S+math.floor(sum(thetas[i] for i in tup) - (r-1)*alpha)
        if 1<=val<=q:
            tot += n*(q-val)-q
    return tot

if __name__=='__main__':
    random.seed(1)
    for q in [7,8]:
        print('=== q',q)
        for n in range(2,7):
            nB=n-1
            # multiset cache tuples
            ms=list(gen_multisets(nB,q))
            best=(10**18,None)
            for trial in range(2000):
                levels=[random.randint(1,q-1) for _ in range(nB)]
                alpha=random.random()
                # random theta in [0,1)
                thetas=[random.random() for _ in range(nB)]
                Lp=sum(u-1 for u in levels)
                tot=n*(n-1)*(q-1)-n*Lp
                for tup in ms:
                    r=len(tup)
                    S=sum(levels[i] for i in tup)
                    val=S+math.floor(sum(thetas[i] for i in tup)-(r-1)*alpha)
                    if 1<=val<=q:
                        tot+= n*(q-val)-q
                slack=tot-Phi(q,n)
                if slack<best[0]: best=(slack,(levels,alpha,thetas,tot))
            print('n',n,'best slack W0-rho-Phi',best[0],'data',best[1][:3] if best[1] else None)

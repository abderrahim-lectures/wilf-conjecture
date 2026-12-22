#!/usr/bin/env python3
from math import comb
import random, sys, time
from chamber_search import multiset_types, eval_int

def phi(q,n): return n*n - comb(n+q-2, q-1)
def Bq(q,n): return min((q-k)*(n*n - comb(n+k-1,k)) for k in range(1,q+1))
def famA(q,n): return phi(q,n) - n*(n-1)

def rand_levels(n, q, rng):
    b=n-1
    # random multiset of levels 1..q-1, sorted, with at least one >=2 (nonconc)
    while True:
        us=tuple(sorted(rng.randrange(1,q) for _ in range(b)))
        if any(u>=2 for u in us): return us

def eval_levels(q, us, D, a, d):
    return eval_int(q, list(us), D, a, d)

def sample_params(us, D, rng, mode):
    # mode 0 uniform, 1 near alpha=1 small offsets, 2 random fraction grid
    if mode==1:
        # a near D: choose c in 1..max(2,D//10), a=D-c
        c=rng.randint(2, max(2, D//10))
        a=D-c
        d=[]
        for u in us:
            if u==1:
                if a+1>=D: return None
                d.append(rng.randint(a+1, min(D-1, a+1+max(1,(D-a)//2))))
            else:
                # small offsets
                hi=max(1,(D-a)+2)
                d.append(rng.randrange(0, min(D, hi)))
        return a,d
    else:
        a=rng.randrange(D)
        d=[]
        for u in us:
            if u==1:
                if a+1>=D: return None
                d.append(rng.randrange(a+1,D))
            else:
                d.append(rng.randrange(D))
        return a,d

def search(q, n, D=60, Nsamp=4000, seed=1):
    rng=random.Random(seed)
    b=n-1
    cache={}
    best={}
    for t in range(Nsamp):
        us=rand_levels(n,q,rng)
        if us not in cache:
            cache[us]=multiset_types(len(us), q)
        mode = 1 if t%2==0 else 0
        pars=sample_params(us,D,rng,mode)
        if pars is None: continue
        a,d=pars
        obj,counts,Lp=eval_int(q,list(us),D,a,d,cache[us])
        if obj < best.get(us, 10**18):
            best[us]=obj
    # also evaluate all-level-2 family A chamber explicitly for reference
    key=tuple([2]*b)
    if key not in cache: cache[key]=multiset_types(b,q)
    fa=eval_int(q,list(key),1000,998,[i+1 for i in range(b)],cache[key])[0]
    top=sorted((v,k) for k,v in best.items())[:8]
    return fa, top

if __name__=="__main__":
    D=int(sys.argv[1]) if len(sys.argv)>1 else 60
    N=int(sys.argv[2]) if len(sys.argv)>2 else 4000
    for q in (10,11,12):
        for n in range(2,7):
            t0=time.time()
            fa,top=search(q,n,D=D,Nsamp=N,seed=hash((q,n))%10000)
            print(f"q={q} n={n} famA={famA(q,n)} search_chamber={fa} top={top[:5]} t={time.time()-t0:.1f}")
            sys.stdout.flush()

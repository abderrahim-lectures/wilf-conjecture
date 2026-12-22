#!/usr/bin/env python3
import heapq, random, sys, time
from math import comb
from collections import defaultdict
sys.path.insert(0,'scripts')
from check_R9 import compute

def apery(m, gens):
    INF=10**30; dist=[INF]*m; dist[0]=0; pq=[(0,0)]
    while pq:
        d,r=heapq.heappop(pq)
        if d!=dist[r]: continue
        for g in gens:
            nr=(r+g)%m; nd=d+g
            if nd<dist[nr]: dist[nr]=nd; heapq.heappush(pq,(nd,nr))
    return dist

def inv_from_gens(m, gens):
    w=apery(m, gens)
    c=max(w)-m+1
    q=-(-c//m)
    if q!=9: return None
    x=[0]*m
    for i in range(1,m):
        if (w[i]-i)%m: return None
        x[i]=(w[i]-i)//m
    return compute(tuple(x),m,9), tuple(x), c

def profiles_n(n):
    res=[]
    def rec(i, rem, cur):
        if i==7:
            if rem==0: res.append(tuple(cur))
            return
        for v in range(rem+1):
            rec(i+1, rem-v, cur+[v])
    for p1 in range(1,n+1):
        rec(1,n-p1,[p1])
    return res

if __name__=='__main__':
    n=int(sys.argv[1]) if len(sys.argv)>1 else 4
    rng=random.Random(int(sys.argv[2]) if len(sys.argv)>2 else 1)
    trials=int(sys.argv[3]) if len(sys.argv)>3 else 20000
    mmax=int(sys.argv[4]) if len(sys.argv)>4 else 50
    profs=profiles_n(n)
    mins={}; found=defaultdict(int); best_overall=None
    t0=time.time()
    for t in range(trials):
        p=rng.choice(profs)
        m=rng.randint(max(2,n+1),mmax)
        rho=rng.randrange(m)
        gens=[]
        ok=True
        for j in range(1,8):
            cnt=p[j-1] - (1 if j==1 else 0)
            if cnt<0: ok=False; break
            if cnt>0:
                lo=j*m-rho; hi=(j+1)*m-rho
                if j==1: lo=m+1
                # choose cnt distinct in [lo,hi)
                if hi-lo<cnt: ok=False; break
                gs=rng.sample(range(lo,hi),cnt)
                gens.extend(gs)
        if not ok: continue
        gens=[g for g in gens if g>0 and g%m!=0]
        if len(set(gens))!=len(gens): continue
        try:
            r=inv_from_gens(m,gens)
        except AssertionError as e:
            print('ASSERTFAIL',m,rho,sorted(gens),e); raise
        if r is None: continue
        d,x,c=r
        prof=tuple(d['p'][1:8])
        if prof!=p: continue
        found[p]+=1
        key=(p,)
        if key not in mins or d['R9']<mins[key][0]:
            mins[key]=(d['R9'],m,rho,tuple(sorted(gens)),d['n'],d['C'],d['alphaq'],x)
        if best_overall is None or d['R9']<best_overall[0]:
            best_overall=(d['R9'],p,m,rho,tuple(sorted(gens)),d['n'],d['C'],d['alphaq'],x)
            print('NEW BEST',best_overall,flush=True)
    print('trials',trials,'time',round(time.time()-t0,1),'found',sum(found.values()),'profiles found',len(found))
    print('BEST',best_overall)
    items=sorted(mins.items(), key=lambda kv:kv[1][0])
    for k,v in items[:20]: print(k,v)

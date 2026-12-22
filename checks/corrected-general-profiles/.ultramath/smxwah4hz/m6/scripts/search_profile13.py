#!/usr/bin/env python3
import heapq, random, sys, time
from math import comb
sys.path.insert(0,'scripts')
from check_R9 import compute

def apery(m, gens):
    # Dijkstra on residues mod m, gens exclude m
    INF=10**30
    dist=[INF]*m; dist[0]=0
    pq=[(0,0)]
    while pq:
        d,r=heapq.heappop(pq)
        if d!=dist[r]: continue
        for g in gens:
            nr=(r+g)%m; nd=d+g
            if nd<dist[nr]:
                dist[nr]=nd; heapq.heappush(pq,(nd,nr))
    return dist

def from_gens(m, gens):
    w=apery(m,gens)
    c=max(w)-m+1
    q=-(-c//m)
    if q!=9: return None
    # Kunz x[i]=(w[i]-i)//m; build tuple
    x=[0]*m
    for i in range(1,m):
        if (w[i]-i)%m!=0: return None
        x[i]=(w[i]-i)//m
    return tuple(x), w

def test(m, rho, a):
    # a list of 3 generators in I_2
    gens=a
    res=from_gens(m, gens)
    if res is None: return None
    x,w=res
    d=compute(x,m,9)
    return d, x

if __name__=='__main__':
    random.seed(1)
    # targeted profile (1,3,0,...) search
    best=None; found=0
    for m in list(range(5,31))+[40,50,60,80,100]:
        for trial in range(2000):
            rho=random.randrange(m)
            lo=2*m-rho; hi=3*m-rho
            a=sorted(random.sample(range(lo,hi),3))
            r=test(m,rho,a)
            if r is None: continue
            d,x=r
            prof=tuple(d['p'][1:8])
            if prof!=(1,3,0,0,0,0,0): continue
            found+=1
            if best is None or d['R9']<best[0]:
                best=(d['R9'],m,rho,a,d['n'],prof,d['C'],d['alphaq'],x)
                print('NEW BEST',best,flush=True)
    print('found',found,'best',best)

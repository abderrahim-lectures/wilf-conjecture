#!/usr/bin/env python3
import heapq, random, math, itertools, json, sys
from fractions import Fraction
import networkx as nx

def apery(gens):
    gens=sorted(set(gens)); m=min(gens)
    dist=[None]*m; dist[0]=0; pq=[(0,0)]
    while pq:
        d,r=heapq.heappop(pq)
        if d!=dist[r]: continue
        for g in gens:
            nr=(r+g)%m; nd=d+g
            if dist[nr] is None or nd<dist[nr]:
                dist[nr]=nd; heapq.heappush(pq,(nd,nr))
    return dist

def invariants_from_apery(dist):
    m=len(dist); assert dist[0]==0 and all(x is not None for x in dist)
    maxw=max(dist); c=maxw-m+1
    q=(c+m-1)//m; rho=q*m-c
    X=set(dist[1:])
    # D targets: sums of two nonzero apery values landing in X
    valset=set(dist); idx={v:i for i,v in enumerate(dist)}
    dec=[False]*m; active=[False]*m; loop=[False]*m
    edges=[]
    for i in range(1,m):
        for j in range(i,m):
            s=dist[i]+dist[j]
            # since positive, s<=maxw necessary
            if s<=maxw and s in valset:
                r=idx[s]
                if r==0: continue
                dec[r]=True; active[i]=active[j]=True
                if i==j: loop[i]=True
                edges.append((i,j))
    D=sum(dec); e=m-D
    # vm via loopy weighted matching
    orig=[i for i in range(1,m) if active[i]]
    loopy=set(i for i in orig if loop[i])
    lam=len(loopy)
    idxv={i:k for k,i in enumerate(orig)}
    G=nx.Graph(); G.add_nodes_from(range(len(orig)))
    for i,j in edges:
        if i==j: continue
        wt=(0 if i in loopy else 1)+(0 if j in loopy else 1)
        if wt>0:
            G.add_edge(idxv[i],idxv[j],weight=wt)
    mw=0
    if G.number_of_edges():
        M=nx.max_weight_matching(G,maxcardinality=False)
        mw=sum(G[u][v]['weight'] for u,v in M)
    vm=lam+mw
    tau=sum((q*m - x + m -1)//m for x in dist[1:]) # ceil((c-x)/m) careful
    # delta = ceil((c-x)/m)
    tau=sum((c-x + m-1)//m for x in dist[1:])
    L=sum(1 for s in range(c) if s==0 or s%m==0 or s>=dist[s%m])
    W=e*L-c
    return dict(m=m,c=c,q=q,rho=rho,e=e,D=D,vm=vm,tau=tau,L=L,W=W,
                X=dist, active=[i for i in orig], loops=sorted(loopy),
                edges=[(i,j) for i,j in edges], dec=[i for i in range(1,m) if dec[i]],
                margin=e*vm-2*D)

def gen_random_special(m,e_extra, rng, max_b=10):
    # choose m, generators m and e_extra random in [m+1,max_b*m], gcd total 1
    for _ in range(100):
        gs=[m]+[rng.randrange(m+1, max_b*m+1) for _ in range(e_extra)]
        if math.gcd(*gs)==1: return gs
    return None

def main():
    rng=random.Random(1)
    # known examples and small test
    for gs in ([5,7],[5,6,9],[14,22,23],[19,21,22,29],[13,18,22,23,33],[2,3],[3,4]):
        inv=invariants_from_apery(apery(gs))
        print(gs, {k:inv[k] for k in ('m','c','q','rho','e','D','vm','margin','W')})
    best=(10**9,None)
    nfail=0; count=0
    for trial in range(20000):
        m=rng.randint(5,80)
        ne=rng.randint(1,min(8,m-1))
        gs=gen_random_special(m,ne,rng,rng.choice([2,3,5,10]))
        if not gs: continue
        dist=apery(gs)
        inv=invariants_from_apery(dist)
        count+=1
        if inv['margin']<0:
            nfail+=1
            print('FAIL',gs,inv)
            break
        if inv['margin']<best[0]:
            best=(inv['margin'],(gs,{k:inv[k] for k in ('m','c','q','rho','e','D','vm','margin')}))
    print('random count',count,'nfail',nfail,'best',best)

if __name__=='__main__': main()

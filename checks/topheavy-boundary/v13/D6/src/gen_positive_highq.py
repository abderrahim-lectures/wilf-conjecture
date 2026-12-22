#!/usr/bin/env python3
# Deterministic sampling of genuine numerical semigroups with q=7..10 via
# Apéry Dijkstra from random generator sets.  Each emitted row is realized by
# the constructed semigroup and is used as a positive control for fast_search.
import random, heapq, os, math

def apery_from_gens(m, gens):
    gs = sorted(set([m]+gens))
    if math.gcd(*gs) != 1: return None
    INF=10**18
    dist=[INF]*m; dist[0]=0
    pq=[(0,0)]
    while pq:
        d,r=heapq.heappop(pq)
        if d!=dist[r]: continue
        for g in gs:
            nr=(r+g)%m; nd=d+g
            if nd<dist[nr]:
                dist[nr]=nd; heapq.heappush(pq,(nd,nr))
    if any(x>=INF for x in dist): return None
    return dist

def row_of_apery(m, w):
    F=max(w)-m; c=F+1
    q=(c+m-1)//m; rho=q*m-c
    if q<2 or q>12: return None
    prim=[False]*m
    for i in range(1,m):
        dec=False
        for j in range(1,m):
            l=(i-j)%m
            if l==0: continue
            if w[j]+w[l]==w[i]: dec=True; break
        prim[i]=not dec
    def lev(x): return (x+rho)//m
    al=[0]*(q+1); p=[0]*(q+1)
    lm=lev(m)
    if lm<=q-1: p[lm]+=1
    elif lm==q: p[q]+=1
    else: return None
    for i in range(1,m):
        L=lev(w[i])
        if L<=q-1:
            al[L]+=1
            if prim[i]: p[L]+=1
        elif L==q:
            if prim[i]: p[q]+=1
            else: al[q]+=1
        else: return None
    H=1+sum(al[1:q])
    if H+al[q]+p[q]!=m: return None
    if p[1]!=1+al[1]: return None
    n=sum(p[1:q]); D=H-n
    delta=sum((q-1-j)*al[j] for j in range(1,q-1))
    e=n+p[q]
    L0=q+sum((q-j)*al[j] for j in range(1,q))
    return [L0]+al[1:q]+p[2:q]+[n,D,delta,al[q],p[q],m,e,rho,0,0]

def main():
    outdir='work/positive_highq'; os.makedirs(outdir,exist_ok=True)
    rng=random.Random(20261222)
    byq={q:[] for q in range(7,11)}
    seen=set(); attempts=0
    while attempts<200000 and any(len(v)<25 for v in byq.values()):
        attempts+=1
        m=rng.randint(7,14)
        k=rng.randint(2,5)
        gens=[rng.randint(m+1,5*m+20) for _ in range(k)]
        w=apery_from_gens(m,gens)
        if w is None: continue
        row=row_of_apery(m,w)
        if row is None: continue
        q=(len(row)-8)//2
        if q not in byq or len(byq[q])>=25: continue
        t=tuple(row)
        if t in seen: continue
        seen.add(t); byq[q].append(row)
    for q,rows in byq.items():
        rows.sort()
        with open(f'{outdir}/rows_q{q}.txt','w') as f:
            for r in rows: f.write(' '.join(map(str,r))+'\n')
    print('wrote', {q:len(v) for q,v in byq.items()})
if __name__=='__main__': main()

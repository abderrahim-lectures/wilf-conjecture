#!/usr/bin/env python3
"""Random exact search for semigroups realizing the LP-hard support-{1,2} profiles
at q=9 in cells near alpha=0 and 1/8."""
import random, heapq, sys, json
from math import comb, gcd

def apery(gens,m):
    INF=10**12
    dist=[INF]*m; dist[0]=0; pq=[(0,0)]
    while pq:
        d,r=heapq.heappop(pq)
        if d!=dist[r]: continue
        for g in gens:
            nr=(r+g)%m; nd=d+g
            if nd<dist[nr]:
                dist[nr]=nd; heapq.heappush(pq,(nd,nr))
    return dist

def check_profile(m,rho,p1,p2):
    c=9*m-rho
    if rho<0 or rho>=m: return None
    # choose offsets
    if m-rho-1 < p1-1: return None
    offs1=random.sample(range(1,m-rho), p1-1)
    offs2=[random.randrange(0,m) for _ in range(p2)]
    prim=[m]+[m+a for a in offs1]+[2*m-rho+b for b in offs2]
    gens=sorted(set(prim+list(range(c,c+m))))
    if gens[0]!=m: return None
    w=apery(gens,m)
    if max(w)!=c+m-1: return None
    # primitive set via decomposable Apery
    wset=set(w); D=set()
    for i in range(1,m):
        wi=w[i]
        # only need check sums equal to some w_j; optimize: for j
        for j in range(1,m):
            s=wi+w[j]
            if s in wset: D.add(s)
    P=[m]+[w[i] for i in range(1,m) if w[i] not in D]
    n=sum(1 for x in P if x<c)
    if n!=p1+p2: return None
    p=[0]*8
    for x in P:
        if x<c:
            j=(x+rho)//m
            if 1<=j<=8: p[j-1]+=1
    if tuple(p)!=(p1,p2,0,0,0,0,0,0): return None
    pq=sum(1 for x in P if x>=c); dq=m-pq
    alpha=[0]*10
    for xx in wset:
        j=(xx+rho)//m
        if j<=9: alpha[j]+=1
    L=sum((9-i)*alpha[i] for i in range(9))
    W0=n*L-9*dq+rho
    Phi=n*n-comb(n+7,8)
    return dict(m=m,rho=rho,c=c,n=n,p=p,P=P[:20],L=L,W0=W0,Phi=Phi,G=W0-Phi,
                offs1=tuple(sorted(offs1)),offs2=tuple(sorted(offs2)))

def cell_rho_values(m,q=9):
    # return rho values in cells near 0 and 1/8 (closed 0, open(0,1/8),closed1/8,open(1/8,1/7),closed1/7)
    vals=[]
    if m>=1:
        vals.append(0)
        vals += [r for r in range(1,m) if 8*r<m]
        if m%8==0: vals.append(m//8)
        vals += [r for r in range(1,m) if 8*r>m and 7*r<m]
        if m%7==0: vals.append(m//7)
    return sorted(set(vals))

if __name__=='__main__':
    random.seed(12345)
    profiles=[(2,1),(3,1),(3,2),(4,1),(4,2),(5,1)]
    results={p:None for p in profiles}
    for trial in range(120000):
        p1,p2=random.choice(profiles)
        m=random.randint(max(4,p1+p2+1), 45)
        rv=cell_rho_values(m)
        if not rv: continue
        rho=random.choice(rv)
        if m-rho<=p1-1: continue
        r=check_profile(m,rho,p1,p2)
        if r:
            prof=(p1,p2)
            if results[prof] is None or r['G']<results[prof]['G']:
                results[prof]=r
                print('FOUND',prof,'G',r['G'],'m',m,'rho',rho,'W0',r['W0'],'offs',r['offs1'],r['offs2'],flush=True)
    print('SUMMARY')
    for p in profiles:
        print(p,results[p])
    json.dump({str(k):v for k,v in results.items()},open('certs/bad_profile_witnesses.json','w'),indent=0)

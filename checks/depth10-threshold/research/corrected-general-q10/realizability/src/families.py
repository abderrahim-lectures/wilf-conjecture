#!/usr/bin/env python3
"""Exact verification of explicit depth-9 families realizing support-{1,2} residual cells.
All arithmetic exact integers (heapq Dijkstra + Kunz check)."""
import heapq
from math import comb

def apery(m, gens):
    INF=10**30
    dist=[INF]*m; dist[0]=0; pq=[(0,0)]
    gs=sorted(set(g for g in gens if g % m))
    while pq:
        d,u=heapq.heappop(pq)
        if d!=dist[u]: continue
        for g in gs:
            v=(u+g)%m; nd=d+g
            if nd<dist[v]:
                dist[v]=nd; heapq.heappush(pq,(nd,v))
    return dist

def invariants(m, gens, q):
    w=apery(m,gens)
    x=[0]*m
    for i in range(1,m):
        assert (w[i]-i)%m==0 and w[i]>=i
        x[i]=(w[i]-i)//m
        assert x[i]>=1
    for i in range(1,m):
        for j in range(1,m):
            s=i+j
            if s<m: assert x[i]+x[j]>=x[s], (m,i,j)
            else: assert x[i]+x[j]+1>=x[s-m], (m,i,j)
    assert max(x[1:])==q, (m,max(x[1:]),q)
    c=max(w)-m+1
    rho=q*m-c
    assert 0<=rho<m
    wset=set(w); D=set()
    for a in range(1,m):
        for b in range(1,m):
            s=w[a]+w[b]
            if s in wset: D.add(s)
    P=sorted(set([m]+[w[i] for i in range(1,m) if w[i] not in D]))
    n=sum(1 for p in P if p<c)
    pq=sum(1 for p in P if p>=c)
    p=[0]*(q-1)
    for pp in P:
        if pp<c:
            j=(pp+rho)//m
            assert 1<=j<=q-1, (m,pp,rho)
            p[j-1]+=1
    assert sum(p)==n
    alpha=[0]*(q+1)
    for ww in wset:
        j=(ww+rho)//m
        assert 0<=j<=q
        alpha[j]+=1
    dq=m-pq
    L=sum((q-i)*alpha[i] for i in range(q))
    W0=n*L-q*dq+rho
    B=min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))
    return dict(m=m,n=n,p=tuple(p),rho=rho,c=c,L=L,dq=dq,W0=W0,B=B,G=W0-B,x=tuple(x[1:]))

def families(q=9):
    out=[]
    # p=(k+1,1,0,...): m=8k+9, gens m, m+1..m+k, 2m+(2k+2)
    for k in range(1, 11):
        m=8*k+9
        gens=[m]+[m+u for u in range(1,k+1)]+[2*m+(2*k+2)]
        inv=invariants(m,gens,q)
        assert inv['p'][:2]==(k+1,1) and all(v==0 for v in inv['p'][2:]), inv['p']
        assert inv['rho']==1 and inv['rho']*8 < m
        out.append(('A',k,inv))
    # p=(k+1,1,0,...), rho=0: m=8k+6, gens m, m+1..m+k, 2m+(2k+1)
    for k in range(1, 11):
        m=8*k+6
        gens=[m]+[m+u for u in range(1,k+1)]+[2*m+(2*k+1)]
        inv=invariants(m,gens,q)
        assert inv['p'][:2]==(k+1,1) and all(v==0 for v in inv['p'][2:]), inv['p']
        assert inv['rho']==0
        out.append(('C',k,inv))
    # p=(k+1,2,0,...): m=8k+13, gens m, m+1..m+k, 2m+(2k+1), 2m+(2k+3)
    for k in range(2, 11):
        m=8*k+13
        gens=[m]+[m+u for u in range(1,k+1)]+[2*m+(2*k+1),2*m+(2*k+3)]
        inv=invariants(m,gens,q)
        assert inv['p'][:2]==(k+1,2) and all(v==0 for v in inv['p'][2:]), inv['p']
        assert inv['rho']==1 and inv['rho']*8 < m
        out.append(('B',k,inv))
    return out

if __name__=='__main__':
    for fam,k,inv in families():
        print(fam,k,'m',inv['m'],'n',inv['n'],'p',inv['p'],'rho',inv['rho'],'W0',inv['W0'],'B9',inv['B'],'G',inv['G'])
    print('ALL FAMILY CHECKS PASSED')

#!/usr/bin/env python3
"""Search profile (1,2) saturated path at general q for strong-form failure, minimal rho."""
import heapq,sys
from math import comb

def stats_q(q,m,rho,dx,dy):
    x=2*m-rho+dx; y=2*m-rho+dy
    if not(0<=dx<dy<m): return None
    c=q*m-rho
    if x>=c or y>=c: return None
    INF=10**30; dist=[INF]*m; dist[0]=0; pq=[(0,0)]
    while pq:
        d,r=heapq.heappop(pq)
        if d!=dist[r]: continue
        for b in (x,y):
            nr=(r+b)%m; nd=d+b
            if nd<dist[nr]: dist[nr]=nd; heapq.heappush(pq,(nd,nr))
    W=[min(dist[r], c+((r-c)%m)) for r in range(m)]
    if c-1 >= W[(c-1)%m]: return None
    Xpos=[w for w in W if w>0]
    sums2={a+b for a in Xpos for b in Xpos}
    P=[m]+[w for w in Xpos if w not in sums2]
    def lev(w): return (w+rho)//m
    p=[0]*(q+1)
    for w in P:
        if w<c:
            j=lev(w)
            if 1<=j<=q-1: p[j]+=1
            else: return None
    n=sum(p)
    alpha=[0]*(q+1); alpha[0]=1; Pset=set(P)
    for w in Xpos:
        j=lev(w)
        if j<=q-1: alpha[j]+=1
        elif j==q and w not in Pset: alpha[q]+=1
        elif j>q: return None
    dq=sum(alpha); L=sum((q-i)*alpha[i] for i in range(q))
    W0=n*L-q*dq+rho
    phi=n*n-comb(n+q-2,q-1)
    return dict(q=q,m=m,rho=rho,x=x,y=y,c=c,p=tuple(p[1:q]),alpha=alpha,dq=dq,L=L,W0=W0,phi=phi,strong=W0-rho-phi,gap=W0-phi)

def search(q,maxrho):
    for rho in range(1,maxrho+1):
        # m >= rho+1 and (q-1)*1 < (q-2)rho-(q-3)m -> (q-3)m < (q-2)rho-(q-1)
        # m < ((q-2)rho-(q-1))/(q-3)
        if q<=3: return None
        num=(q-2)*rho-(q-1)
        if num<=0: continue
        mhi=(num-1)//(q-3)  # strict < num/(q-3)
        for m in range(rho+1,mhi+1):
            rhs=(q-2)*rho-(q-3)*m
            # (q-1)*dy < rhs
            ymax=(rhs-1)//(q-1)
            if ymax<1: continue
            for dy in range(1,min(m-1,ymax)+1):
                for dx in range(0,dy):
                    st=stats_q(q,m,rho,dx,dy)
                    if st and st['p']==(1,2)+(0,)*(q-3) and st['strong']<0:
                        return st
        if rho%50==0: print('q',q,'rho',rho,flush=True)
    return None

if __name__=='__main__':
    q=int(sys.argv[1]); maxrho=int(sys.argv[2]) if len(sys.argv)>2 else 300
    print('RESULT',search(q,maxrho))

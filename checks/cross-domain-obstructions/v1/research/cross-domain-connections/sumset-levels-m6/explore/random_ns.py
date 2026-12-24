import random, heapq
from math import gcd

def apery_gens(gens):
    m=min(gens)
    dist=[None]*m; dist[0]=0; h=[(0,0)]
    while h:
        d,r=heapq.heappop(h)
        if dist[r]!=d: continue
        for g in gens:
            nr=(r+g)%m; nd=d+g
            if dist[nr] is None or nd<dist[nr]:
                dist[nr]=nd; heapq.heappush(h,(nd,nr))
    return m,dist

def inv_from_apery(m,dist):
    if any(d is None for d in dist): return None
    maxw=max(dist); rstar=dist.index(maxw)
    rho=(m-1-rstar)%m
    q=(maxw+rho)//m
    ell=[(dist[i]+rho)//m for i in range(m)]
    absL=sum(q-e for e in ell)
    nz=set(dist[1:])
    prim_top=0; prim_low=0
    for i in range(1,m):
        wi=dist[i]; dec=False
        for a in range(1,m):
            wa=dist[a]
            if wa>=wi: continue
            if (wi-wa) in nz: dec=True; break
        if not dec:
            if wi<q*m-rho: prim_low+=1
            else: prim_top+=1
    n=prim_low+1
    dq=m-prim_top
    W0=n*absL-q*dq+rho
    return dict(m=m,q=q,rho=rho,c=q*m-rho,absL=absL,dq=dq,n=n,pq=prim_top,W0=W0,W=W0+prim_top*(absL-q),ell=ell,dist=dist)

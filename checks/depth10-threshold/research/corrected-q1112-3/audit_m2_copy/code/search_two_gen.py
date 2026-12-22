import heapq, sys

def eval_gens(m, gens):
    # small mod m Dijkstra
    INF=10**18
    dist=[INF]*m; dist[0]=0; pq=[(0,0)]
    arcs=[(g%m,g) for g in gens if g%m!=0]
    # dedup keep min per residue
    best={}
    for r,g in arcs:
        if r not in best or g<best[r]: best[r]=g
    arcs=list(best.items())
    while pq:
        d,u=heapq.heappop(pq)
        if d!=dist[u]: continue
        for r,g in arcs:
            v=u+r; v%=m; nd=d+g
            if nd<dist[v]: dist[v]=nd; heapq.heappush(pq,(nd,v))
    if any(x>=INF for x in dist): return None
    w=dist[:]
    F=max(w)-m; c=F+1; q=(c+m-1)//m; rho=q*m-c
    # primitive Apéry
    wp=[0]+w[1:] # w0=0
    decomp=[False]*m
    for a in range(1,m):
        for b in range(1,m):
            r=(a+b)%m
            if r==0: continue
            if wp[a]+wp[b]==wp[r]: decomp[r]=True
    prim=[]; 
    for r in range(1,m):
        if not decomp[r]: prim.append(wp[r])
    n=1+sum(1 for x in prim if x<c)
    pq_top=sum(1 for x in prim if c<=x<c+m)
    dq=m-pq_top
    L=c-sum((w[i]-i)//m for i in range(1,m))
    W0=n*L-q*dq+rho
    return W0,q,rho,n,pq_top,L

if __name__=='__main__':
    # sanity m=14 d=2
    print('check14', eval_gens(14,[14*2+8,14*2+9]))
    negs=[]
    for m in range(2,14):
        for d in range(1,31):
            for u in range(1,m):
                for v in range(u+1,m):
                    g1=d*m+u; g2=d*m+v
                    res=eval_gens(m,[g1,g2])
                    if res is None: continue
                    W0,q,rho,n,pqt,L=res
                    if W0<0:
                        negs.append((m,d,u,v,W0,q,rho,n,pqt,L))
                        
                        if len(negs)<=20: print('NEG',m,d,u,v,W0,q,rho,n,pqt,L)
    print('total negs',len(negs))

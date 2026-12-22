import heapq

def apery(m, gens, c):
    INF=10**40
    dist=[INF]*m; dist[0]=0; pq=[(0,0)]
    gs=sorted(set(g for g in gens if g%m))
    while pq:
        dd,u=heapq.heappop(pq)
        if dd!=dist[u]: continue
        for g in gs:
            v=(u+g)%m; nd=dd+g
            if nd<dist[v]: dist[v]=nd; heapq.heappush(pq,(nd,v))
    return [min(dist[i], c+((i-c)%m)) for i in range(m)]

def inv_from_apery(w,m,c):
    def inS(x): return x>=0 and x>=w[x%m]
    q=(c+m-1)//m; rho=q*m-c
    Lset=[x for x in range(c) if inS(x)]; L=len(Lset)
    Spos=set(Lset); Spos.discard(0); Spos|=set(range(c,c+m))
    def prim(x): return not any((x-y) in Spos for y in Spos if 0<y<=x//2)
    Pb=[x for x in Lset if x>0 and prim(x)]
    p=[0]*(q+1); n=0
    for x in Pb:
        j=(x+rho)//m; p[j]+=1; n+=1
    pq=sum(1 for x in range(c,c+m) if prim(x))
    dq=m-pq
    e=n+pq; W0=n*L-q*dq+rho; W=e*L-c
    alpha=[0]*(q+1); alpha[0]=1
    for x in range(1,c):
        if inS(x):
            j=(x+rho)//m
            if j<=q-1: alpha[j]+=1
    alpha[q]=sum(1 for x in range(c,c+m) if inS(x) and not prim(x))
    return dict(m=m,c=c,q=q,rho=rho,n=n,profile=tuple(p[1:q]),alpha=tuple(alpha),pq=pq,dq=dq,L=L,W0=W0,W=W)

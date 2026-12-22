import heapq, sys

def dijkstra(m, gens):
    INF=10**18
    dist=[INF]*m; dist[0]=0; pq=[(0,0)]
    best={}
    for g in gens:
        r=g%m
        if r==0: continue
        if r not in best or g<best[r]: best[r]=g
    arcs=list(best.items())
    while pq:
        d,u=heapq.heappop(pq)
        if d!=dist[u]: continue
        for r,g in arcs:
            v=(u+r)%m; nd=d+g
            if nd<dist[v]: dist[v]=nd; heapq.heappush(pq,(nd,v))
    if any(x>=INF for x in dist): return None
    return dist

def eval_with_tail(m,q,rho,D):
    c=q*m-rho
    # conductor exactly c: c-1 not in S = <m,gens> union [c,inf)
    if D[(c-1)%m] <= c-1: return None
    w=[min(D[i], c+((i-c)%m)) for i in range(m)]
    # primitive Apery elements: no sum of two positive Apéry elements
    wp=w[:]  # w[0]=0
    decomp=[False]*m
    for a in range(1,m):
        for b in range(1,m):
            r=(a+b)%m
            if r!=0 and wp[a]+wp[b]==wp[r]: decomp[r]=True
    prim=[w[r] for r in range(1,m) if not decomp[r]]
    n=1+sum(1 for x in prim if x<c)
    pq_top=sum(1 for x in prim if c<=x<c+m)
    dq=m-pq_top
    g=sum((w[i]-i)//m for i in range(1,m))
    L=c-g
    W0=n*L-q*dq+rho
    return W0,q,c,n,pq_top,L,dq

def scan(mmax=13, qcap=500, verbose=True):
    negs=[]
    for m in range(2,mmax+1):
        for rho in range(m):
            top=m-rho-1
            specs=[]
            # level1 offset u in [1,top] (u>0)
            # level2 offset v in [-rho,top], v!=0
            # profiles: (l0,l1) in {(1,1) ordered u<v, (1,2), (2,2) ordered}
            for u in range(1,top+1):
                for v in range(u+1,top+1):
                    specs.append((1,u,1,v))
            for u in range(1,top+1):
                for v in range(-rho,top+1):
                    if v==0: continue
                    if (v-u)%m==0: continue
                    specs.append((1,u,2,v))
            for u in range(-rho,top+1):
                if u==0: continue
                for v in range(u+1,top+1):
                    if v==0: continue
                    specs.append((2,u,2,v))
            for l0,u0,l1,u1 in specs:
                g0=l0*m+u0; g1=l1*m+u1
                D=dijkstra(m,[g0,g1])
                if D is None: continue
                maxD=max(D)
                # c=qm-rho <= maxD needed for conductor check? scan q range
                qlo=max(3,l0+1,l1+1)
                qhi=min(qcap,(maxD+rho)//m + 2)
                for q in range(max(3,qlo),qhi+1):
                    res=eval_with_tail(m,q,rho,D)
                    if res is None: continue
                    W0,q2,c,n,pqt,L,dq=res
                    # restrict to support-{1,2} n=3? check n=3 and primitive levels? just report all neg
                    if W0<0:
                        if n==3 and pqt>=0:
                            # check generators are primitive below c levels 1/2
                            pass
                        negs.append((m,q,rho,g0,g1,W0,n,L,dq,pqt))
                        if verbose and len(negs)<=30:
                            print('NEG m=%d q=%d rho=%d gens=%d,%d W0=%d n=%d L=%d dq=%d pq=%d'%(m,q,rho,g0,g1,W0,n,L,dq,pqt),flush=True)
    print('total negs',len(negs))
    return negs

if __name__=='__main__':
    mmax=int(sys.argv[1]) if len(sys.argv)>1 else 13
    qcap=int(sys.argv[2]) if len(sys.argv)>2 else 500
    scan(mmax,qcap)

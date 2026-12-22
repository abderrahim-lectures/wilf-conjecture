import heapq
from math import comb

def dist_from_offsets(m,rho,U1,U2):
    # generators: m+u (u in U1 offsets 1..m-rho-1); 2m+v (v in U2 offsets -rho..m-rho-1)
    tau=m-rho
    gens=[]
    for u in U1:
        assert 1<=u<=tau-1
        gens.append(m+u)
    for v in U2:
        assert -rho<=v<=tau-1 and v!=0
        gens.append(2*m+v)
    INF=10**30
    dist=[INF]*m; dist[0]=0
    pq=[(0,0)]
    best={}
    for g in gens:
        r=g%m
        if r and (r not in best or g<best[r]): best[r]=g
    gs=list(best.items())
    while pq:
        d,u=heapq.heappop(pq)
        if d!=dist[u]: continue
        for r,g in gs:
            v=(u+r)%m; nd=d+g
            if nd<dist[v]: dist[v]=nd; heapq.heappush(pq,(nd,v))
    return dist

def ap_analyze(m,rho,q,U1,U2):
    c=q*m-rho
    if c<=0: return None
    dist=dist_from_offsets(m,rho,U1,U2)
    INF=10**30
    X=[min(dist[i], c+((i-c)%m)) for i in range(m)]
    if max(X)!=c+m-1: return None
    # primitives: B elements U1,U2 must be exactly primitives below c; check no other primitive at 3..q-1
    # determine decomposable among X: X[i]=sum of two nonzero Apéry? equivalently sum of >=2 B; compute min number of B summands for each X value?
    # use indices: dec[i] true if exists a,b>=1 X[a]+X[b]==X[i]
    Xset={X[i]:i for i in range(m)}
    dec=set()
    vals=[X[i] for i in range(1,m)]
    for i in range(1,m):
        wi=X[i]
        for j in range(i,m):
            s=wi+X[j]
            if s<=c+m-1 and s in Xset: dec.add(Xset[s])
    # primitive residues among X below c (level<q) and top
    # expected below-c primitives: U1 residues (u) and U2 residues (v%m)
    B1=set(u for u in U1)
    B2=set(v%m for v in U2)
    if B1 & B2 or 0 in B1 or 0 in B2: return None
    for i in range(1,m):
        lev=(X[i]+rho)//m
        if lev>q: return None
        if lev<q:
            isprim = i not in dec
            expected = (i in B1) or (i in B2)
            if isprim!=expected: return None
    # top primitives p_q = undec residues at level q
    p=[0]*(q+1); p[1]=1
    for i in range(1,m):
        lev=(X[i]+rho)//m
        if i not in dec:
            if lev>q: return None
            p[lev]+=1
    # top fill primitives at q included
    # check profile support {1,2}
    if p[2]<1 or any(p[j] for j in range(3,q)): return None
    # alpha_j for j<=q-1 counts all X_i at level j; alpha_q excludes primitives
    alpha=[0]*(q+1); alpha[0]=1
    for i in range(1,m):
        lev=(X[i]+rho)//m
        alpha[lev]+=1
    alpha_q=alpha[q]-p[q]
    n=sum(p[1:q])
    L=sum((q-i)*(alpha[i] if i<q else 0) for i in range(q))
    dq=m-p[q]
    W0=n*L-q*dq+rho
    # beta minimal length counts? optional
    return dict(m=m,rho=rho,q=q,c=c,U1=list(U1),U2=list(U2),p=p,alpha=alpha,alpha_q=alpha_q,n=n,L=L,dq=dq,pq=p[q],W0=W0,W0rho=W0-rho,X=X,dec=dec,B1=B1,B2=B2)

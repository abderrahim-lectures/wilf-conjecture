import heapq, math, sys, itertools, random

def apery_from_gens(m, gens):
    # gens are actual generator values (residue nonzero); returns minimal weight each residue
    INF=10**18
    dist=[INF]*m; dist[0]=0
    pq=[(0,0)]
    gs=[]
    for g in gens:
        r=g%m
        if r==0: continue
        if dist[r]>g: pass
        gs.append((r,g))
    # dedup minimal per residue
    best={}
    for r,g in gs:
        if r not in best or g<best[r]: best[r]=g
    gs=[(r,g) for r,g in best.items()]
    while pq:
        d,u=heapq.heappop(pq)
        if d!=dist[u]: continue
        for r,g in gs:
            v=(u+r)%m; nd=d+g
            if nd<dist[v]: dist[v]=nd; heapq.heappush(pq,(nd,v))
    return dist

def invariants(m, rho, q, U1, U2):
    # U1 offsets 1..tau-1; U2 offsets in [-rho,tau-1], residue mod m
    tau=m-rho
    gens=[]
    for u in U1: gens.append(m+u)
    for v in U2:
        if v>=0: gens.append(2*m+v)
        else: gens.append(2*m+v)
    # Actually level2 primitive y=2m+v always
    dist=apery_from_gens(m, gens)
    c=q*m-rho
    # ensure unreachable? m and generators generate all residues? check
    if any(x>=10**17 for x in dist): return None
    # conductor check: max Apéry must c+m-1
    if max(dist)!=c+m-1: return None
    X=[min(dist[i], c+((i-c)%m)) for i in range(m)]
    # primitive check
    vals=set(X[1:])
    dec=set()
    for i in range(1,m):
        wi=X[i]
        for j in range(i,m):
            s=wi+X[j]
            if s>c+m-1: break
            r=s%m
            if X[r]==s: dec.add(r)
    prim=[i for i in range(1,m) if i not in dec]
    # level counts/profile
    p=[0]*(q+1); alpha=[0]*(q+1); alpha[0]=1
    # m primitive in level1
    p[1]+=1
    for i in range(1,m):
        lev=(X[i]+rho)//m
        if lev<=q: alpha[lev]+=1
        if i in prim:
            if lev<=q: p[lev]+=1
    # p_q counted above at lev q; alpha_q excludes prim -> alpha_q=alpha[q]-p[q]
    alpha_q=alpha[q]-p[q]
    n=sum(p[1:q])
    L=sum((q-i)*alpha[i] for i in range(q)) # alpha[0..q-1] from X including primitives
    dq=m-p[q]
    W0=n*L-q*dq+rho
    if any(p[j] for j in range(3,q)) or p[2]<1: return None
    return dict(m=m,rho=rho,q=q,p=p,alpha=alpha,alpha_q=alpha_q,n=n,L=L,dq=dq,pq=p[q],W0=W0,W0rho=W0-rho,X=X,dec=dec,prim=prim,U1=U1,U2=U2)

def check_q_from(m,rho,U1,U2):
    tau=m-rho; gens=[m+u for u in U1]+[2*m+v for v in U2]
    dist=apery_from_gens(m,gens)
    if any(x>=10**17 for x in dist): return None
    c=max(dist)-m+1
    if c<=0: return None
    q=(c+m-1)//m; rho2=q*m-c
    if rho2!=rho: return None
    return invariants(m,rho,q,U1,U2)

# random search over a=0,b=2 for various m,rho
best={}
random.seed(1)
for m in range(10,91):
    for rho in range(0,m-1):
        tau=m-rho
        for trial in range(10):
            v1=random.randrange(-rho,tau)
            v2=random.randrange(-rho,tau)
            if v1==v2 or v1%m==0 or v2%m==0: continue
            rec=check_q_from(m,rho,[],[v1,v2])
            if rec:
                key=(rec['q'],rec['n'])
                if key not in best or rec['W0']<best[key]['W0']:
                    best[key]=rec
print('found',len(best))
for key in sorted(best):
    r=best[key]
    print(key,'W0',r['W0'],'rho',r['rho'],'m',r['m'],'U2',r['U2'],'L',r['L'],'dq',r['dq'],'pq',r['pq'],'alpha',r['alpha'],'p',r['p'])

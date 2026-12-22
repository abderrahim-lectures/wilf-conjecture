import heapq, random, itertools, math, sys

def apery(m, gens):
    INF=10**18
    dist=[INF]*m; dist[0]=0
    pq=[(0,0)]
    gs=[]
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

def evaluate(m,rho,V):
    # V offsets in [-rho,m-rho-1], nonzero mod m
    gens=[2*m+v for v in V]
    dist=apery(m,gens)
    if any(x>=10**17 for x in dist): return None
    mx=max(dist); c=mx-m+1
    if c<=0: return None
    q=(c+m-1)//m; rho2=q*m-c
    if rho2!=rho: return None
    # X=dist (all Apéry are reachable or top? If gcd gens=1 all residues reachable; dist may exceed max? max is max dist)
    X=dist
    # primitive residues: X[i] not sum of two nonzero X
    # for a=0 gens size1 are the only below-c primitives (plus m)
    # profile support check via levels/p
    p={1:1}
    n=1
    # determine primitive Apéry elements (all levels)
    vals=dist
    dec=set()
    for i in range(1,m):
        wi=vals[i]
        for j in range(i,m):
            s=wi+vals[j]
            if s>mx: break
            r=s%m
            if vals[r]==s: dec.add(i); dec.add(j) # careful dec is elements; residue i if its value decomposed
    # recompute dec residues properly
    dec=set()
    for i in range(1,m):
        for j in range(i,m):
            s=vals[i]+vals[j]
            if s>mx: break
            r=s%m
            if vals[r]==s: dec.add(r)
    prim=[i for i in range(1,m) if i not in dec]
    p=[0]*(q+1); p[1]=1
    for i in prim:
        lev=(vals[i]+rho)//m
        if lev<=q: p[lev]+=1
        else: return None
    # profile support {1,2}, p2=b
    if p[2]<1 or any(p[j] for j in range(3,q)): return None
    if p[2]!=len(V): return None
    # check no primitives level >q (shouldn't)
    # alpha
    alpha=[0]*(q+1); alpha[0]=1
    for i in range(1,m):
        lev=(vals[i]+rho)//m
        if lev<=q: alpha[lev]+=1
    # alpha_q should exclude prim: our alpha counts all X_i; need alpha_q=|X_q\P|
    alpha[q]-=p[q]
    n=sum(p[1:q])
    L=sum((q-i)*(alpha[i] if i<q else 0) for i in range(q))
    # Wait |L| uses alpha_i for i<=q-1 (counts all X_i, including primitives; alpha_q not included)
    dq=m-p[q]
    W0=n*L-q*dq+rho
    return dict(m=m,rho=rho,q=q,V=V,p=p,alpha=alpha,n=n,L=L,dq=dq,pq=p[q],W0=W0,W0rho=W0-rho)

best={}
random.seed(2)
for b in [1,2,3,4]:
  for m in range(2*b+3,121):
    for trial in range(200):
        rho=random.randrange(0,m-1)
        tau=m-rho
        pool=list(range(-rho,0))+list(range(1,tau))
        if len(pool)<b: continue
        V=random.sample(pool,b)
        rec=evaluate(m,rho,V)
        if rec:
            key=(b,rec['q'])
            if key not in best or rec['W0']<best[key]['W0']:
                best[key]=rec
  print('done b',b,flush=True)
  for key in sorted((k for k in best if k[0]==b), key=lambda x:x[1]):
    r=best[key]
    print('b',b,'q',r['q'],'W0',r['W0'],'rho',r['rho'],'m',r['m'],'V',sorted(r['V']),'n',r['n'],'L',r['L'],'dq',r['dq'],'pq',r['pq'],'alpha',r['alpha'],flush=True)

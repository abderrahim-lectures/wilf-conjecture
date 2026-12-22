import random, heapq
from math import comb

def apery_gens(m,gens):
    INF=10**30
    dist=[INF]*m; dist[0]=0; pq=[(0,0)]
    while pq:
        d,r=heapq.heappop(pq)
        if d!=dist[r]: continue
        for g in gens:
            nr=(r+g)%m; nd=d+g
            if nd<dist[nr]:
                dist[nr]=nd; heapq.heappush(pq,(nd,nr))
    return dist

def inv_from_gens(m,gens,C):
    ap=apery_gens(m,list(gens))
    apS=[min(ap[r], C+((r-C)%m)) for r in range(m)]
    # conductor check
    if apS[(C-1)%m] <= C-1: return None
    A=set(apS); A.discard(0); Al=sorted(A)
    sums2=set()
    # for z up to C+m-1, check if z=a+b
    for i,a in enumerate(Al):
        for b in Al:
            s=a+b
            if s<C+m: sums2.add(s)
    P=[m]+[a for a in Al if a not in sums2]
    Pset=set(P)
    Pbelow=[p for p in P if p<C]
    n=len(Pbelow)
    rho=9*m-C
    p=[0]*8
    for z in Pbelow:
        j=(z+rho)//m
        if 1<=j<=8: p[j-1]+=1
        else: return None
    L=sum(max(0,(C-apS[r])//m+ (1 if apS[r]<C else 0)) for r in range(m))
    # careful count: elements w, w+m,... < C => if w<C then floor((C-1-w)/m)+1
    L=sum(((C-1-apS[r])//m+1) for r in range(m) if apS[r]<C)
    d9=sum(1 for z in apS if C<=z<C+m and z not in Pset)
    W0=n*L-9*d9+rho
    G=W0-(n*n-comb(n+7,8))
    return dict(m=m,C=C,rho=rho,n=n,p=tuple(p),G=G,W0=W0,L=L,d9=d9,Pbelow=Pbelow)

def sample_profile(p_target, trials=20000, mmax=60):
    # choose m,rho and random gens in levels corresponding to p_target
    p1=p_target[0]; b1=p1-1
    rng=random.Random(12345+sum(p_target))
    best=None; cnt=0
    for _ in range(trials):
        m=rng.randint(6,mmax); rho=rng.randrange(m); C=9*m-rho
        gens=[m]
        # choose b1 elements in level1, and p_j elements in level j for j>=2
        ok=True
        # level1 interval (m, 2m-rho)
        need=[]
        for _ in range(b1): need.append((1,m))
        for j in range(2,9):
            for _ in range(p_target[j-1]): need.append((j,j*m-rho))
        for lev,lo in need:
            hi=(lev+1)*m-rho-1
            if lo+1>hi: ok=False; break
            x=rng.randint(max(lo+1,m+1),hi)
            gens.append(x)
        if not ok: continue
        inv=inv_from_gens(m,sorted(set(gens)),C)
        if inv is None: continue
        if inv['p']!=tuple(p_target): continue
        cnt+=1
        if best is None or inv['G']<best['G']:
            best=inv
    return cnt,best

if __name__=='__main__':
    from multiprocessing import Pool
    profs=[(3,1,0,0,0,0,0,0),(2,2,0,0,0,0,0,0),(4,1,0,0,0,0,0,0),(3,2,0,0,0,0,0,0),
           (5,1,0,0,0,0,0,0),(4,2,0,0,0,0,0,0),(6,1,0,0,0,0,0,0)]
    for p in profs:
        cnt,best=sample_profile(p, trials=3000, mmax=45)
        print(p,'count',cnt,'best G',None if best is None else best['G'], None if best is None else (best['m'],best['rho'],best['W0'],best['L'],best['d9']),flush=True)

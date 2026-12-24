import random, heapq
from semigroup_exact import Bfun

def apery_trunc_multi(m, offsets, rho, q):
    c=q*m-rho
    gens=[m]+[m+u for u in offsets]
    if min(gens)!=m or max(gens)>=c or len(set(gens))<len(gens): return None
    dist=[None]*m; dist[0]=0; h=[(0,0)]
    while h:
        d,r=heapq.heappop(h)
        if dist[r]!=d: continue
        for g in gens:
            nr=(r+g)%m; nd=d+g
            if dist[nr] is None or nd<dist[nr]:
                dist[nr]=nd; heapq.heappush(h,(nd,nr))
    if any(d is None for d in dist): return None
    w=[dist[r] if dist[r]<c else c+((r-c)%m) for r in range(m)]
    if max(w)!=c+m-1: return None
    if c-1>=w[(c-1)%m]: return None
    return w

def fast_invariants(w,m,q,rho):
    c=q*m-rho
    ell=[(w[r]+rho)//m for r in range(m)]
    if max(ell)!=q: return None
    absL=sum(q-e for e in ell)
    nz=set(w[1:])
    prim_top=0; prim_low=0
    for i in range(1,m):
        wi=w[i]; dec=False
        # need efficient decomposability test: wi - w_a in nz
        for a in range(1,m):
            wa=w[a]
            if wa>=wi: continue
            if (wi-wa) in nz: dec=True; break
        if not dec:
            if wi<c: prim_low+=1
            else: prim_top+=1
    n=prim_low+1
    dq=m-prim_top
    W0=n*absL - q*dq + rho
    return dict(absL=absL,dq=dq,n=n,pq=prim_top,W0=W0,W=W0+prim_top*(absL-q),ell=ell)

if __name__=='__main__':
    rng=random.Random(0)
    bad=0; tested=0; maxr=0; examples=[]
    for m in range(10,61):
        for q in [4,5,6,7,8,9,10,11]:
            for trial in range(40):
                rho=rng.randrange(0,m-1)
                k=rng.randrange(1,min(4,m))
                offsets=rng.sample(range(-rho,m-rho), k)
                if 0 in offsets: continue
                w=apery_trunc_multi(m,offsets,rho,q)
                if w is None: continue
                inv=fast_invariants(w,m,q,rho)
                if inv is None or inv['n']<1: continue
                if inv['W0']<-10**12: continue
                tested+=1
                if inv['dq']>inv['absL']:
                    bad+=1
                    if len(examples)<5: examples.append((m,q,rho,offsets,inv))
                maxr=max(maxr, inv['dq']/inv['absL'])
    print('tested',tested,'dq>|L| bad',bad,'maxratio',maxr)
    for e in examples: print(e)

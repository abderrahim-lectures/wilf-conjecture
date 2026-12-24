#!/usr/bin/env python3
import heapq, random, math

def apery_trunc(m, u, v, rho, q):
    """Apry set of S = (<m,m+u,m+v> cap [0,c)) u [c,inf), c=q*m-rho.
    Offsets u,v can be negative; generators g1=m+u,g2=m+v must be >0 and <c.
    Returns (ok, w, q_actual, rho_actual)."""
    c = q*m - rho
    gens = [m, m+u, m+v]
    if min(gens) != m or max(gens) >= c: return None
    dist = [None]*m; dist[0]=0
    h=[(0,0)]
    while h:
        d,r=heapq.heappop(h)
        if dist[r]!=d: continue
        for g in gens:
            nr=(r+g)%m; nd=d+g
            if dist[nr] is None or nd<dist[nr]:
                dist[nr]=nd; heapq.heappush(h,(nd,nr))
    w=[]
    for r in range(m):
        if dist[r] is None or dist[r] >= c:
            w.append(c + ((r - c) % m))
        else:
            w.append(dist[r])
    # conductor must be c: max(w)==c+m-1
    if max(w) != c + m - 1: return None
    # check c-1 notin S: c-1 >= w[(c-1)%m]
    if c-1 >= w[(c-1)%m]: return None
    return w

def invariants_from_w(w, m, q, rho, n=3):
    c=q*m-rho
    # levels
    ell=[(w[r]+rho)//m for r in range(m)]
    if max(ell)!=q: return None
    # |L| = sum (q-ell_r)
    absL=sum(q-e for e in ell)
    if absL < 0: return None
    # primitives among Apry: w_i decomposable iff exists nonzero Apry a,b with w_a+w_b=w_i
    nz=set(w[1:])
    prim=0; decom=0
    for i in range(1,m):
        wi=w[i]
        dec=False
        for a in range(1,m):
            wa=w[a]
            if wa>=wi: continue
            if (wi-wa) in nz:
                dec=True; break
        if dec: decom+=1
        else: prim+=1
    # primitives below c: should be n-1 nonzero Apry plus m = n ; primitives above c: p_q
    p_low=sum(1 for i in range(1,m) if w[i]<c and w[i] not in nz) # placeholder
    # count primitives with w<c among nonzero Apry: need recompute
    prim_low=0; prim_top=0
    for i in range(1,m):
        wi=w[i]; dec=False
        for a in range(1,m):
            wa=w[a]
            if wa>=wi: continue
            if (wi-wa) in nz:
                dec=True; break
        if not dec:
            if wi<c: prim_low+=1
            else: prim_top+=1
    # n = prim_low+1 (m itself); should equal n if offsets valid
    n_actual=prim_low+1
    if n_actual!=n: return None
    pq=prim_top
    dq=m-pq
    W0=n*absL - q*dq + rho
    return dict(W0=W0,absL=absL,pq=pq,dq=dq,ell=ell,prim_low=prim_low,prim_top=prim_top)

def search(q, M=120, rho_list=None, seed=1):
    best=None
    rng=random.Random(seed)
    for m in range(4, M+1):
        rhos = range(0, min(m-1, M)) if rho_list is None else rho_list
        for rho in range(0, m-1):
            # offsets in [-rho, m-rho), nonzero
            lo=-rho; hi=m-rho
            # Random sampling if too many
            pairs=[]
            if (hi-lo-1)**2 <= 20000:
                for u in range(lo,hi):
                    if u==0: continue
                    for v in range(u+1,hi):
                        if v==0: continue
                        pairs.append((u,v))
            else:
                for _ in range(200):
                    u=rng.randrange(lo,hi); v=rng.randrange(lo,hi)
                    if u==0 or v==0 or u==v: continue
                    if u>v: u,v=v,u
                    pairs.append((u,v))
            for u,v in pairs:
                if m+u<=0 or m+v<=0: continue
                w=apery_trunc(m,u,v,rho,q)
                if w is None: continue
                inv=invariants_from_w(w,m,q,rho)
                if inv is None: continue
                if best is None or inv['W0']<best[0]:
                    best=(inv['W0'],m,rho,u,v,inv['absL'],inv['dq'],inv['pq'])
    return best

if __name__=='__main__':
    import sys
    q=int(sys.argv[1]); M=int(sys.argv[2]) if len(sys.argv)>2 else 80
    print(q, search(q,M,seed=q))

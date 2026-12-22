import heapq
from math import comb

def Phi(q,n): return -comb(n,3)-sum(comb(n+r-2,r) for r in range(4,q))

def inv_from_generators(m,rho,q,us):
    c=q*m-rho
    xs=[m+u for u in us]
    assert all(u>=0 and u<m-rho for u in us), (us,m-rho)
    # Dijkstra over residues with baseline top
    dist=[c + ((r-c)%m) for r in range(m)]
    dist[0]=0
    pq=[(0,0)]; items=[(x%m,x) for x in xs]
    while pq:
        d,r=heapq.heappop(pq)
        if d!=dist[r]: continue
        for gr,g in items:
            nr=(r+gr)%m; nd=d+g
            if nd<dist[nr]:
                dist[nr]=nd; heapq.heappush(pq,(nd,nr))
    # levels alpha and decomposability
    alpha=[0]*(q+1); alpha[0]=1
    Xlow=[]
    for r in range(m):
        w=dist[r]
        if w==0: continue
        j=(w+rho)//m
        if j<0 or j>q: return None
        if j<q:
            alpha[j]+=1; Xlow.append((r,w))
    # decomposable via sums of two positive S elements equals Apéry
    dec=set()
    # only summands <c
    small=[(r,w) for r,w in enumerate(dist) if w>0 and w<c]
    small.append((0,m)) # m residue0
    # Note dist[0]=0; positive multiple m is m
    for i,(ri,wi) in enumerate(small):
        for rj,wj in small:
            s=wi+wj
            if s>=c+m: continue
            rr=s%m
            if s==dist[rr]: dec.add(rr)
    # primitive generators below c: m plus Xlow residues not dec
    plev=[0]*(q+1); plev[1]+=1
    for r,w in Xlow:
        if r not in dec:
            plev[(w+rho)//m]+=1
    n=sum(plev[1:q])
    # top prim/decomp
    top=0
    for r in range(1,m):
        w=dist[r]; j=(w+rho)//m
        if j==q:
            if r in dec: alpha[q]+=1
            else: top+=1; plev[q]+=1
    profile=tuple(plev[1:q])
    dq=sum(alpha) # should m-top
    assert dq==m-top,(dq,m,top)
    L=sum((q-j)*alpha[j] for j in range(q))
    W0=n*L-q*dq+rho
    W=len([1 for j in range(1,q) for _ in range(plev[j])]) # wrong
    # e=1 + #primitive below excluding m + top
    e=1+sum(plev[2:q])+top
    W=e*L-c
    return dict(m=m,rho=rho,c=c,q=q,us=us,alpha=alpha,profile=profile,n=n,dq=dq,L=L,W0=W0,W=W,top=top,gap=W0-Phi(q,n),F=W0-rho,phi=Phi(q,n))

if __name__=='__main__':
    q=30; ntarget=3
    best=(10**9,None)
    hits=[]
    # t=14 pattern expects n computed 3
    for m in range(29,250):
        for rho in range(0,m):
            # K roughly (2-R)*m/t; search all K 0..m-rho-2 maybe
            for K in range(0,m-rho-1):
                # require u1=K,u2=K+1 <m-rho
                r=inv_from_generators(m,rho,q,[K,K+1])
                if not r: continue
                if r['n']!=3 or r['profile']!=(3,)+(0,)*(q-2): continue
                g=r['gap']
                if g<best[0]: best=(g,r)
                if g<0:
                    hits.append(r)
                    print('HIT',r)
                    raise SystemExit
    print('best',best)

import heapq
from math import comb

def Phi(q,n): return -comb(n,3)-sum(comb(n+r-2,r) for r in range(4,q))

def inv_general(m,rho,q,gens):
    """gens are minimal generators (besides m), each in [m,c). S=<m,gens> U [c,inf)."""
    c=q*m-rho
    if any(g<m or g>=c for g in gens): return None
    dist=[c + ((r-c)%m) for r in range(m)]
    dist[0]=0
    pq=[(0,0)]; items=[(g%m,g) for g in gens]
    while pq:
        d,r=heapq.heappop(pq)
        if d!=dist[r]: continue
        for gr,g in items:
            nr=(r+gr)%m; nd=d+g
            if nd<dist[nr]:
                dist[nr]=nd; heapq.heappush(pq,(nd,nr))
    # levels and alpha
    alpha=[0]*(q+1); alpha[0]=1
    Xlow=[]
    for r in range(1,m):
        w=dist[r]; j=(w+rho)//m
        if j<0 or j>q: return None
        if j<q:
            alpha[j]+=1; Xlow.append((r,w))
    # decomposable Apéry via sum of two positive S elements
    # pos minimal per residue: m for 0, dist[r] for r>0
    small=[w for w in dist if 0<w<c]
    small.append(m)
    dec=set()
    for wi in small:
        # pairs
        for wj in small:
            s=wi+wj
            if s>=c+m: continue
            rr=s%m
            if s==dist[rr]: dec.add(rr)
    # Note duplicates small okay
    plev=[0]*(q+1); plev[1]+=1 # m
    Pbelow=[m]
    for r,w in Xlow:
        if r not in dec:
            plev[(w+rho)//m]+=1
            Pbelow.append(w)
    top=0
    for r in range(1,m):
        w=dist[r]; j=(w+rho)//m
        if j==q:
            if r in dec: alpha[q]+=1
            else: top+=1; plev[q]+=1
    n=sum(plev[1:q])
    prof=tuple(plev[1:q])
    dq=sum(alpha)
    assert dq==m-top,(dq,m,top)
    Lsize=sum((q-j)*alpha[j] for j in range(q))
    W0=n*Lsize-q*dq+rho
    # e = primitive below c excluding m + top +1 = n + top? n includes m; P∩I_q top; what about primitive generators in I_{q-1} etc included n. So e=n+top.
    e=n+top
    W=e*Lsize-c
    assert W==W0+top*(Lsize-q)
    return dict(m=m,c=c,q=q,rho=rho,gens=gens,Pbelow=Pbelow,alpha=alpha,profile=prof,n=n,dq=dq,L=Lsize,W0=W0,W=W,top=top,F=W0-rho,gap=W0-Phi(q,n),phi=Phi(q,n))

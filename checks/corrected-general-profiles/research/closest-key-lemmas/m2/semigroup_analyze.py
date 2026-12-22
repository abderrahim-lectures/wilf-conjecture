#!/usr/bin/env python3
"""Exact analyzer for numerical semigroups from generators or Bacher data.
Computes Ap(S,m) by Dijkstra, c, q, rho, levels, alpha_j, p_j, primitives, n, |L|, d_q, W0, W.
All integer arithmetic."""
import heapq
from math import gcd, comb

def apery_full(gens,m,c):
    # Ap of <m> U gens U [c,inf): init with c-residue elements
    dist=[None]*m
    for r in range(m):
        # smallest >=c congruent r mod m
        dist[r]=c + ((r-c)%m)
    dist[0]=0
    import heapq
    pq=[(d,r) for r,d in enumerate(dist)]
    heapq.heapify(pq)
    while pq:
        d,r=heapq.heappop(pq)
        if dist[r]!=d: continue
        for g in gens:
            if g % m ==0: continue
            nr=(r+g)%m
            nd=d+g
            if nd<dist[nr]:
                dist[nr]=nd
                heapq.heappush(pq,(nd,nr))
    return m,dist

def apery(gens, m=None):
    gens=sorted(set(g for g in gens if g>0))
    if m is None: m=gens[0]
    assert min(gens)==m
    INF=None
    dist=[None]*m
    dist[0]=0
    pq=[(0,0)]
    edges=[g % m for g in gens if g % m !=0]
    w=[g for g in gens if g % m !=0]
    # Actually each gen g gives edge r-> (r+g)%m weight g
    while pq:
        d,r=heapq.heappop(pq)
        if dist[r]!=d: continue
        for g in gens:
            nr=(r+g)%m
            nd=d+g
            if dist[nr] is None or nd<dist[nr]:
                dist[nr]=nd
                heapq.heappush(pq,(nd,nr))
    assert all(x is not None for x in dist), 'gens not coprime?'
    return m,dist

def analyze_from_generators(gens):
    m,dist=apery(gens)
    Ap=sorted(dist)
    c=max(Ap)-m+1
    pos=set(x for x in Ap if x>0)
    # primitives: x in pos not sum of two elements of pos
    # compute sumset intersection with pos
    decomp=set()
    poslist=sorted(pos)
    # O(|pos|^2) but stop when sum >= c+m
    for i,a in enumerate(poslist):
        for b in poslist[i:]:
            s=a+b
            if s>=c+m: break
            if s in pos:
                decomp.add(s)
    prim=(pos-decomp)|{m}
    return invariants(m,dist,c,prim)

def analyze_bacher(h,a,b,n,d=None,gas=False):
    """Bacher canonical family. n = |Gamma|+1 = ell. d=max Delta (default base (h+1) powers)."""
    from fractions import Fraction as F
    # predecessor
    ap=bp=None
    for bp0 in range(1,h+1):
        if (a*bp0-1)%b==0:
            ap0=(a*bp0-1)//b
            if gcd(ap0,bp0)==1 and bp0+b>h:
                ap,bp=bp0,ap0
                break
    # careful return order
    # above ap is numerator; fix:
    for bp0 in range(1,h+1):
        if (a*bp0-1)%b==0:
            ap0=(a*bp0-1)//b
            if gcd(ap0,bp0)==1 and bp0+b>h:
                ap,bp=ap0,bp0
                break
    if n>=2:
        Delta=[0]+[(h+1)**i for i in range(0,n-2)]
        assert len(Delta)==n-1
    else:
        Delta=[]
    if d is None:
        d=max(Delta) if Delta else 0
    m=(b+bp)*(h*d+1)-b*bp*d
    maxGamma=(a+ap)*(h*d+1)-a*bp*d+d
    c=h*maxGamma+1-m
    base=(a+ap)*(h*d+1)-a*bp*d
    Gamma=[base+dd for dd in Delta]
    gens=[m]+Gamma
    m2,dist=apery_full(gens,m,c)
    c2=max(dist)-m+1
    pos=set(x for x in dist if x>0)
    decomp=set()
    poslist=sorted(pos)
    # optimize using hash
    for i,x in enumerate(poslist):
        # sums with y>=x
        for j in range(i,len(poslist)):
            s=x+poslist[j]
            if s>=c+m: break
            if s in pos: decomp.add(s)
    prim=(pos-decomp)|{m}
    return invariants(m,dist,c,prim), dict(m=m,c_formula=c,c_ap=c2,Gamma=Gamma,Delta=Delta,ap=ap,bp=bp)

def invariants(m,dist,c,prim):
    Ap=sorted(dist)
    q=(c+m-1)//m
    rho=q*m-c
    Ibound=[j*m-rho for j in range(q+2)]
    alpha=[0]*(q+1)
    p=[0]*q  # p_j for j=1..q-1 stored index j-1
    for x in Ap:
        # level j with jm-rho <= x < (j+1)m-rho
        j=(x+rho)//m
        if j<=q-1: alpha[j]+=1
        else: pass
    # primitives below c
    Pbelow=[x for x in prim if x<c]
    n=len(Pbelow)
    for x in Pbelow:
        j=(x+rho)//m
        if 1<=j<=q-1: p[j-1]+=1
        elif j==0: pass
    Ptop=[x for x in prim if c<=x<c+m]
    p_q=len(Ptop)
    # alpha_q = |X_q \ P| = (#Ap in I_q) - p_q
    Xq=[x for x in Ap if c<=x<c+m]
    alpha_q=len(Xq)-p_q
    alpha[q]=alpha_q
    d_q=sum(alpha)
    Lsize=sum((q-i)*alpha[i] for i in range(q))
    W0=n*Lsize-q*d_q+rho
    e=len(prim)
    W=e*Lsize-c
    return dict(m=m,c=c,q=q,rho=rho,n=n,p=tuple(p),alpha=tuple(alpha),p_q=p_q,
                L=Lsize,d_q=d_q,W0=W0,e=e,W=W,Nprimes=len(prim),prim=sorted(prim),
                Ap=Ap)

if __name__=='__main__':
    # check known examples
    gens=[105046700315] # too big; skip
    # small Bacher example S=<14,22,23>_56
    r,meta=analyze_bacher(3,5,3,3)
    print('Bacher S(3,5/3,3) n=3:', {k:r[k] for k in ['m','c','q','rho','n','p','W0','W','L','d_q','e']})
    print('meta c',meta['c_formula'],meta['c_ap'])

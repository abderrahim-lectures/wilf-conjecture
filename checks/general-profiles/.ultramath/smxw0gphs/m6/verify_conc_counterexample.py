#!/usr/bin/env python3
"""Exact verification of a concentrated q=12, n=5 numerical semigroup with
W0-rho < Phi_12(5), refuting the strong concentrated Key Lemma.
All computations are exact integers (Dijkstra over Z/m with explicit cap c)."""
import heapq
from math import comb

def Phi(q,n):
    return -comb(n,3) - sum(comb(n+r-2,r) for r in range(4,q))

def verify(m, rho, q, us, verbose=True):
    c=q*m-rho
    xs=[m+u for u in us]
    gens=[m]+xs
    # baseline: least integer >= c in each residue class mod m
    dist=[c + ((r-c) % m) for r in range(m)]
    dist[0]=0
    pq=[(0,0)]
    # shortest generated sum per residue (only generators xs matter mod m; m is 0 mod m)
    items=[(x % m, x) for x in xs]
    while pq:
        d,r=heapq.heappop(pq)
        if d!=dist[r]: continue
        for gr,g in items:
            nr=(r+gr)%m; nd=d+g
            if nd<dist[nr]:
                dist[nr]=nd
                heapq.heappush(pq,(nd,nr))
    # Conductor check: max Apéry - m + 1 == c
    maxap=max(dist)
    assert maxap-m+1==c, (maxap-m+1,c)
    # Actual conductor: all >=c in S by definition; c-1 must not be generated.
    # c-1 in S iff c-1 >= dist[(c-1)%m].
    assert c-1 < dist[(c-1)%m], "conductor smaller"
    # Sums below c+m: only Apéry representatives with level <= q matter.
    # levels
    alpha=[0]*(q+1)
    Xlow=[]  # positive Apéry elements with level <= q-1 (i.e. < c) plus m separately
    all_ap=[0]*m
    for r,w in enumerate(dist):
        all_ap[r]=w
        if w==0: continue
        j=(w+rho)//m
        assert 0<=j<=q, (w,j)
        if j<=q-1:
            alpha[j]+=1
            Xlow.append((r,w))
    alpha[0]+=1 # w_0=0
    # minimal generators: m plus Apéry elements not expressible as sum of two positive Apéry
    # Any such summands must be below c (top Apéry already >=c, sum >=c+m+m? >=c+m)
    pos_ap=[(0,m)] + Xlow  # positive Apéry-capable minimal S elements; multiples of m covered by m
    # Mark decomposable residues by pairs; check exact value equals dist[r]
    dec=set()
    # include multiples m: sum w + t*m cannot equal Apéry (w-m contradiction), so only Apéry summands
    for i in range(len(Xlow)):
        ri,wi=Xlow[i]
        # pair with itself and later/all
        for j in range(i,len(Xlow)):
            rj,wj=Xlow[j]
            s=wi+wj
            r=s%m
            if s==dist[r]:
                dec.add(r)
    # also sum of m? m not Apéry, can't equal Apéry as argued; sum of two positive S with one <=? proof
    # Primitive generators below c = m and Xlow residues not dec? Actually Xlow elements by definition
    # may include sums; minimal generators are those not dec. m is minimal.
    P_below=[m]+[w for r,w in Xlow if r not in dec]
    # Count levels of primitive generators below c
    plev=[0]*(q+1)
    plev[1]+=1 # m
    for r,w in Xlow:
        if r not in dec:
            plev[(w+rho)//m]+=1
    n=sum(plev[1:q])
    # Top primitive p_q: residues with level q and not dec (can they be dec by lower? dec computed)
    top_count=0
    for r,w in enumerate(dist):
        if w==0: continue
        j=(w+rho)//m
        if j==q:
            if r in dec:
                alpha[q]+=1
            else:
                top_count+=1
                plev[q]+=1
    # Check all m residues accounted: alpha levels <q + alpha_q + p_q = m
    assert sum(alpha)+top_count==m, (sum(alpha),top_count,m)
    # Profile must be concentrated (p1=n, others 0)
    profile=tuple(plev[1:q])
    assert profile==(n,)+(0,)*(q-2), profile
    # Compute d_q directly via minimal pair sums, independent of alpha identity.
    # smallest positive S element per residue: m for residue 0, dist[r] for r>0.
    pos=[m if r==0 else dist[r] for r in range(m)]
    # Only summands < c+m can have sum < c+m; if pos[r]<c+m. There are few below c (715) plus top huge -> pairs involving top >=c sum >c+m.
    small=[(r,w) for r,w in enumerate(pos) if w<c]
    # minpair per residue
    INF=10**30
    minpair=[INF]*m
    for i,(ri,wi) in enumerate(small):
        for rj,wj in small:
            s=wi+wj
            if s>=c+m: continue
            rr=s%m
            if s<minpair[rr]: minpair[rr]=s
    # For each s in [c,c+m), unique residue r=s%m; s is in D iff s>=minpair[r].
    dq=0
    for r in range(m):
        s=c+((r-c)%m)
        if s>=minpair[r]: dq+=1
    assert dq==sum(alpha), (dq,sum(alpha))
    Lsize=sum((q-j)*alpha[j] for j in range(q))
    W0=n*Lsize-q*dq+rho
    W=len(P_below+[None]*0) # placeholder
    # e=|P|: P_below + top primitive count; note top primitive count included
    e=len(P_below)+top_count
    W=e*Lsize-c
    # Known identity W=W0+p_q(|L|-q)
    assert W==W0+top_count*(Lsize-q), (W,W0,top_count,Lsize)
    F=W0-rho
    ph=Phi(q,n)
    res=dict(m=m,c=c,q=q,rho=rho,xs=xs,alpha=alpha,profile=profile,n=n,dq=dq,Lsize=Lsize,
             W0=W0,W=W,e=e,top_count=top_count,F=F,Phi=ph,F_minus_Phi=F-ph,W0_minus_Phi=W0-ph)
    if verbose:
        for k,v in res.items(): print(f'{k} = {v}')
    return res

if __name__=='__main__':
    r=verify(1_000_000, 665_000, 12, [223_000,223_001,223_020,223_400])
    assert r['F_minus_Phi']==-7
    assert r['W0_minus_Phi']>0
    print('CERTIFIED: concentrated q=12,n=5 with W0-rho = Phi_12(5)-7, while W0-Phi_12(5)=%d>0'%r['W0_minus_Phi'])

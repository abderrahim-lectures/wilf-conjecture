import heapq, math
from explore_own import phi

def apery(m, gens, c):
    # gens include elements not multiples? compute min sum for each residue using Dijkstra on Z/m
    # use generator values; include minimal generators
    dist=[c + ((r - c) % m) for r in range(m)]
    dist[0]=0
    pq=[(0,0)]
    # all residues have finite baseline from [c,∞); relax downward via generators
    # reduce gens mod m keeping minimal positive weight per residue
    best={}
    for g in gens:
        r=g%m
        if r==0: continue
        if r not in best or g<best[r]: best[r]=g
    items=list(best.items())
    # Dijkstra dense maybe m 1e6, edges 4, ~ okay ~ several sec in Python too slow maybe use shortest path coin
    # Instead since all generators <2m, use iterative rounds? m1e6*4 heap ~ 4m operations ~ ~5s maybe okay
    while pq:
        d,r=heapq.heappop(pq)
        if dist[r]!=d: continue
        for gr,g in items:
            nr=(r+gr)%m; nd=d+g
            if dist[nr] is None or nd<dist[nr]:
                dist[nr]=nd; heapq.heappush(pq,(nd,nr))
    return dist

def analyze(m,rho,q,us):
    c=q*m-rho
    gens=[m]+[m+u for u in us]
    # Instead of Dijkstra over m=1e6, can enumerate multiset sums up to maybe 10 and fill; but let's Dijkstra maybe memory/time
    dist=apery(m,gens[1:],c)
    assert all(d is not None for d in dist)
    cmax=max(dist)-m+1
    # profile/min gens: Apéry w_i is primitive iff no j,k>0 with wj+wk=wi
    # compute sums by sorted set? use residues and check disallowed
    # Minimal generator iff for all u in Ap nonzero, w_i - w_j notin S (or w_j+w_k=w_i)
    # We can check: w_i primitive if for every generator? Actually minimal generators of <gens>∪[c,∞) include gens below c plus top.
    # Just compute S membership below c+m; w_i decomposable iff exists j in 1..m-1 with dist[j]+dist[(i-j)%m]==dist[i] (j nonzero)
    # Too O(m^2). Use generating semigroup below c+m with gens list; w_i in P iff no s in S with 0<s<w_i and w_i-s in S.
    # But for checking F need alpha levels and p_q. Could use known formula d_q=m-p_q, need p_q count primitive top.
    # Test primitive via Kunz: for each i, check if w_i-g >=0 belongs S for some generator generator g (not m) OR? Minimal generating set below c are gens by construction; any Apéry not in gens is decomposable? If w_i<c and not gens then sum of gens; if w_i≥c it's top residue; could be decomposable by sum of two S elements <w_i. Such a decomposition must use generators <c or m, so can check if w_i-g ∈ S for some g∈gens (including? subtract m would contradict Apéry; so g in non-m gens and w_i-g∈S).
    def inS(s):
        if s<0: return False
        r=s%m
        return s>=dist[r]
    # levels
    alpha=[0]*(q+1)
    plev=[0]*(q+1)
    for s in dist:
        if s==0: continue
        j=(s+rho)//m
        if j<0 or j>q:
            print('level out',s,j); return None
        # primitive?
        prim=True
        for g in gens[1:]:
            if s>g and inS(s-g):
                prim=False;break
        if prim:
            plev[j]+=1
            # minimal generator maybe check g itself
        if j<q:
            alpha[j]+=1
        else:
            if not prim: alpha[q]+=1
    # alpha0 includes 0? our alpha[0]=0 because skipped 0; add 1
    alpha[0]+=1
    n=sum(plev[:q]) # P∩L levels 1..q-1 plus m? m not in dist! gens includes m level1
    # add m to P∩L and p1
    n+=1; plev[1]+=1
    prof=tuple(plev[1:q])
    dq=sum(alpha)
    Lsize=sum((q-j)*alpha[j] for j in range(q))
    W0=n*Lsize-q*dq+rho
    return dict(c=c,cmax=cmax,alpha=alpha,plev=plev,prof=prof,n=n,dq=dq,Lsize=Lsize,W0=W0,F=W0-rho,gap=W0-phi(q,n))

if __name__=='__main__':
    m=1000000; q=12; rho=665000
    us=[223000+0,223000+1,223000+20,223000+400]
    print('us',us,'c',q*m-rho)
    r=analyze(m,rho,q,us)
    print(r)
    print('Phi',phi(q,r['n']) if r else None,'gap W0-Phi',r['gap'] if r else None,'F-Phi',(r['F']-phi(q,r['n'])) if r else None)

from math import comb
from kunz import invariants_kunz, Phi, trunc_T, valid_kunz

def kunz_from_gens(gens, m, c):
    # gens contains m and generators; compute Apéry w_r as shortest path in residues mod m with weights gens
    import heapq
    INF=10**18
    dist=[INF]*m; dist[0]=0
    pq=[(0,0)]
    while pq:
        d,r=heapq.heappop(pq)
        if d!=dist[r]: continue
        for a in gens:
            nr=(r+a)%m; nd=d+a
            if nd<dist[nr]:
                dist[nr]=nd; heapq.heappush(pq,(nd,nr))
    x=tuple((dist[r]-r)//m for r in range(1,m))
    assert valid_kunz(x,m), (m,x[:10])
    return x, dist

def inv_from_gens(gens, m, c):
    # the full semigroup is <gens> U [c,inf); add [c,c+m) generators for Apery computation
    full=sorted(set(gens)|set(range(c,c+m)))
    x,dist=kunz_from_gens(full,m,c)
    inv=invariants_kunz(x,m)
    assert inv['c']==c, (inv['c'],c,inv['q'])
    return inv,dist

def beta_structure(inv):
    # compute beta_{j,r}: Apéry elements in levels j, exact minimal number of A=P cap L sums
    m=inv['m']; q=inv['q']; c=inv['c']; rho=inv['rho']; P=inv['P']; X=inv['X'] if 'X' in inv else None
    # reconstruct S, X, P from inv['S']
    S=inv['S']; Sset=set(S); P=inv['P']; Pset=set(P)
    # A = P cap L
    A=[p for p in P if p<c]
    # compute min number of A summands (not using m; m is in A but sums with m not Apéry; DP)
    INF=10**9
    lim=c+m
    dp=[INF]*(lim+1); dp[0]=0
    for v in range(1,lim+1):
        best=INF
        for a in A:
            if a<=v and dp[v-a]+1<best: best=dp[v-a]+1
        dp[v]=best
    # X: Apéry elements positive
    w=inv['w']
    def inS(s):
        if s<0: return False
        if s%m==0: return True
        return s>=w[s%m]
    X=[s for s in S if s>0 and not inS(s-m)]
    beta={}
    for z in X:
        j=(z+rho)//m
        if j<=q-1:
            r=dp[z]; beta[(j,r)]=beta.get((j,r),0)+1
        elif j==q and z not in Pset:
            r=dp[z]; beta[(j,r)]=beta.get((j,r),0)+1
    return beta,A,dp

def print_inv(inv):
    print({k:inv[k] for k in ['m','c','q','rho','n','p','alpha','L','dq','W0','pq']})

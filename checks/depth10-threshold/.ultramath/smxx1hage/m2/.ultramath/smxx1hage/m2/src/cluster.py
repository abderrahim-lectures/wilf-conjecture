"""Fast exact invariants for semigroups S = <m, primitives below c> U [c, inf),
where the given primitives below c are Apéry elements (verified).
Exact integer arithmetic; no floating point.
"""
import heapq
from math import comb

def apery_dijkstra(m, gens):
    """min sum of generators (incl m, gens) for each residue mod m; None if unreachable"""
    dist = [None]*m
    dist[0] = 0
    pq = [(0,0)]
    gs = sorted(set(list(gens)+[m]))
    while pq:
        d,u = heapq.heappop(pq)
        if dist[u] != d: continue
        for g in gs:
            v = (u+g) % m
            nd = d+g
            if dist[v] is None or nd < dist[v]:
                dist[v] = nd
                heapq.heappush(pq,(nd,v))
    return dist

def invariants_cluster(m, prims, c, verbose=False):
    """S = <m> U prims U [c,inf) (prims all < c, positive).
    Returns exact invariants; asserts the prims are exactly the primitive
    elements below c and c is the conductor."""
    prims = sorted(set(prims))
    dist = apery_dijkstra(m, prims)
    # Apéry: min(dist[r], top(r)) with top(r) = least >= c congruent r mod m
    X = []
    for r in range(m):
        top = c + ((r - c) % m)
        if dist[r] is None or top < dist[r]:
            X.append(top)
        else:
            X.append(dist[r])
    X = [int(x) for x in X]
    assert max(X) == c + m - 1, ("max Ap", max(X), c+m-1)
    q = (c + m - 1)//m
    rho = q*m - c
    def level(x): return (x + rho)//m
    # X below c
    Xb_idx = [(r,x) for r,x in enumerate(X) if x < c]
    Xb = sorted(x for r,x in Xb_idx)
    # min pair sum per residue among nonzero X below c
    INFLARGE = 10**30
    minsum = [INFLARGE]*m
    nz = [x for x in Xb if x > 0]
    # O(|nz|^2) pairs
    for i,a in enumerate(nz):
        for b in nz[i:]:
            r = (a+b) % m
            s = a+b
            if s < minsum[r]:
                minsum[r] = s
    # primitives below c: x in X_below>0 with x < minsum[x % m]
    PcapL = [m]
    for x in nz:
        if x < minsum[x % m]:
            PcapL.append(x)
    assert sorted(PcapL) == sorted(set(prims)|{m}), ("prims not equal to primitives below c", sorted(set(PcapL)^(set(prims)|{m}))[:20])
    P_q = []
    for r,x in enumerate(X):
        if c <= x < c+m and x < minsum[r]:
            P_q.append(x)
    # alpha
    alpha = [0]*(q+1)
    for x in X:
        l = level(x)
        if l <= q-1:
            alpha[l] += 1
    Pset = set(PcapL) | set(P_q)
    alpha[q] = len([x for x in X if level(x)==q and x not in Pset])
    p = [0]*(q+1)
    for x in PcapL:
        l = level(x)
        assert l <= q-1, ("primitive below c at level q?!", x, l)
        p[l] += 1
    p[q] = len(P_q)
    d_q = 1 + sum(alpha[1:q]) + alpha[q]
    assert d_q == m - p[q]
    L = [x for x in range(c) if dist[x % m] is not None and dist[x % m] <= x]
    # faster: x in S below c iff dist[x % m] <= x
    ell = sum(1 for x in range(c) if dist[x % m] is not None and dist[x % m] <= x)
    Lformula = sum((q-i)*alpha[i] for i in range(q))
    assert ell == Lformula, (ell, Lformula)
    n = len(PcapL)
    W0 = n*ell - q*d_q + rho
    e = n + p[q]
    W = e*ell - c
    assert W == W0 + p[q]*(ell-q)
    return dict(m=m,c=c,q=q,rho=rho,n=n,profile=tuple(p[1:q]),p=p,alpha=alpha,
                ell=ell,d_q=d_q,X=X,PcapL=PcapL,P_q=P_q,W0=W0,W=W,e=e)

def Bq(q,n):
    return min((q-k)*(n*n-comb(n+k-1,k)) for k in range(1,q+1))

if __name__ == "__main__":
    # sanity: known witnesses
    inv = invariants_cluster(14, [36,37], 98)
    print("q7 witness:", inv['q'],inv['profile'],inv['alpha'],inv['ell'],inv['W0'])
    # concentrated q=5 example: theta=1/3, m=3M, prims = 4M + a_t, a_t=5^(t-1), t=1..6
    b=6; B=5
    a=[B**(t) for t in range(b)]
    M=60000
    m=3*M
    prims=[4*M + x for x in a]
    c=5*m
    inv = invariants_cluster(m, prims, c)
    print("conc q5 b6:", "m",inv['m'],"q",inv['q'],"rho",inv['rho'],"n",inv['n'],
          "profile",inv['profile'],"alpha",inv['alpha'],"|L|",inv['ell'],
          "d_q",inv['d_q'],"W0",inv['W0'],"W",inv['W'],"Bq",Bq(inv['q'],inv['n']))

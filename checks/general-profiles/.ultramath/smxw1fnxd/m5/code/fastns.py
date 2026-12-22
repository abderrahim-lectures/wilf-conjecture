import heapq, random
from math import comb
from code.ns import Phi

def apery_dijkstra(m, gens):
    """gens: iterable of integers (not necessarily minimal), all >0. Returns Apéry list w[0..m-1]
    or None if gcd(m,gens)!=1 or some residue unreachable."""
    INF = 10**18
    dist = [INF]*m
    dist[0] = 0
    pq = [(0,0)]
    glist = [g for g in gens if g % m != 0]
    while pq:
        d,u = heapq.heappop(pq)
        if d != dist[u]: continue
        for g in glist:
            v = (u + g) % m
            nd = d + g
            if nd < dist[v]:
                dist[v] = nd
                heapq.heappush(pq,(nd,v))
    if any(x==INF for x in dist): return None
    return dist

class FastSG:
    def __init__(self, m, gens):
        # gens includes m implicitly; ensure m not needed in dijkstra
        w = apery_dijkstra(m, gens)
        if w is None:
            raise ValueError("gcd")
        self.m = m
        self.w = w
        self.c = max(w) - m + 1
        self.q = (self.c + m - 1)//m
        self.rho = self.q*m - self.c
        self.g = sum((w[i]-i)//m for i in range(m))
        self.nL = self.c - self.g
        # P via X sums
        Xp = [x for x in w if x != 0]
        sums = set()
        for a in Xp:
            for b in Xp:
                sums.add(a+b)
        self.P = sorted([m] + [x for x in Xp if x not in sums])
        self.Pset = set(self.P)
        self.e = len(self.P)
        self.n = sum(1 for p in self.P if p < self.c)
        self.pq = sum(1 for p in self.P if p >= self.c)
        q = self.q
        def lev(s): return (s + self.rho)//m
        p = [0]*(q+1)
        for gg in self.P:
            if gg < self.c:
                j = lev(gg)
                if 1 <= j <= q-1:
                    p[j] += 1
        self.p = p
        self.Lp = sum((j-1)*p[j] for j in range(1,q))
        self.W0 = self.n*self.nL - q*(self.m - self.pq) + self.rho
        self.beta = None

    def compute_beta(self):
        m,q,rho = self.m,self.q,self.rho
        def lev(s): return (s+rho)//m
        B = [g for g in self.P if g < self.c and g != m]
        Xset = set(self.w); Pset = self.Pset
        minr = {}
        current = {0}
        for r in range(1,q+1):
            current = {a+b for a in current for b in B}
            for v in current:
                if v in Xset and v not in minr:
                    minr[v]=r
        beta = [[0]*(q+1) for _ in range(q+1)]
        for v,r in minr.items():
            if r<2: continue
            j=lev(v)
            if j<=q-1: beta[j][r]+=1
            elif j==q and v not in Pset: beta[q][r]+=1
        self.beta=beta
        self.T=[sum(beta[j][r] for j in range(r,q+1)) for r in range(q+1)]

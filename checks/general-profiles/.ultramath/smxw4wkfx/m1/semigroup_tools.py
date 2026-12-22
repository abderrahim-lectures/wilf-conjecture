"""Exact invariants for numerical semigroups (bitset + Apery/Dijkstra)."""
from math import comb
import heapq

def phi(q, n):
    if q <= 1:
        return 0
    return n*n - comb(n+q-2, q-1)

def compute_from_apery(w):
    """w: list length m, w[r] = Apery element congruent r mod m, w[0]=0."""
    m = len(w)
    assert w[0] == 0
    c = max(w) - m + 1
    q = (c + m - 1)//m
    rho = q*m - c
    limit = c + m
    mask = 0
    for r in range(m):
        base = w[r]
        if base >= limit:
            continue
        cnt = (limit-1-base)//m + 1
        for k in range(cnt):
            mask |= 1 << (base + k*m)
    Lmask = mask & ((1 << c) - 1)
    L = [i for i in range(c) if (Lmask >> i) & 1]
    Lsize = len(L)
    Lposmask = Lmask & ~1
    Dmask = 0
    for y in L:
        if y > 0:
            Dmask |= (Lposmask << y)
    Dmask &= (1 << limit) - 1
    Pmask = (mask & ~Dmask & ~1) & ((1 << limit)-1)
    P = [i for i in range(limit) if (Pmask >> i) & 1]
    Iqmask = ((1 << (c+m)) - 1) ^ ((1 << c) - 1)
    Dqmask = Dmask & Iqmask
    dq = Dqmask.bit_count()
    PcapL = [x for x in P if x < c]
    n = len(PcapL)
    Pq = [x for x in P if c <= x < c+m]
    p_q = len(Pq)
    prof = []
    for j in range(1, q):
        a = j*m - rho; b = (j+1)*m - rho
        prof.append(sum(1 for x in P if a <= x < b))
    X = list(w)
    alpha = []
    for j in range(0, q):
        a = j*m - rho; b = (j+1)*m - rho
        alpha.append(sum(1 for x in X if a <= x < b))
    a = q*m - rho; b = (q+1)*m - rho
    alpha.append(sum(1 for x in X if a <= x < b and x not in P))
    W0 = n*Lsize - q*dq + rho
    e = len(P)
    W = e*Lsize - c
    return dict(m=m, c=c, q=q, rho=rho, L=L, Lsize=Lsize, n=n, P=P, PcapL=PcapL,
                Pq=Pq, p_q=p_q, X=X, alpha=alpha, prof=prof, dq=dq,
                Dq=[x for x in range(c,c+m) if (Dqmask>>x)&1],
                W0=W0, W=W, e=e, phi=phi(q,n), slack=W0-phi(q,n),
                W0_minus_rho=W0-rho)

def apery_from_generators(gens):
    gens = sorted(set(g for g in gens if g > 0))
    m = gens[0]
    INF = 10**30
    dist = [INF]*m
    dist[0] = 0
    pq = [(0,0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d != dist[r]:
            continue
        for g in gens:
            nr = (r + g) % m
            nd = d + g
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    assert all(x < INF for x in dist)
    return dist

def compute(gens):
    return compute_from_apery(apery_from_generators(gens))

def kunz_valid(x, m):
    for i in range(1, m):
        xi = x[i-1]
        for j in range(1, m):
            s = i+j
            if s < m:
                if xi + x[j-1] < x[s-1]:
                    return False
            elif s > m:
                if xi + x[j-1] + 1 < x[s-m-1]:
                    return False
    return True

def apery_from_kunz(x):
    m = len(x)+1
    return [0] + [x[i-1]*m + i for i in range(1, m)]

def compute_kunz(x):
    return compute_from_apery(apery_from_kunz(x))

if __name__ == "__main__":
    tests = [[4677,5681,5682,5737,5747],[5,7],[5,7,8,9,11],[22,24,27]]
    for gens in tests:
        r = compute(gens)
        print(gens, {k:r[k] for k in ['m','c','q','rho','n','Lsize','dq','W0','W','phi','slack']})

def apery_truncated(gens, c0):
    """Apery of <gens> U [c0, infinity)."""
    gens = sorted(set(g for g in gens if g > 0))
    m = gens[0]
    INF = 10**30
    dist = [INF]*m
    dist[0] = 0
    pq = [(0,0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d != dist[r]:
            continue
        for g in gens:
            nr = (r + g) % m
            nd = d + g
            if nd < dist[nr]:
                dist[nr] = nd
                heapq.heappush(pq, (nd, nr))
    for r in range(m):
        base = c0 + ((r - c0) % m)
        if base < dist[r]:
            dist[r] = base
    return dist

def compute_semigroup(gens, conductor=None):
    if conductor is None:
        return compute(gens)
    return compute_from_apery(apery_truncated(gens, conductor))

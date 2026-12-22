from math import gcd, comb
import heapq

def apery_ge(m, gens, c):
    """Ap(S,m) for S = <m,gens> u [c,inf); returns list dist of length m or None"""
    INF = float('inf')
    dist = [INF]*m; dist[0] = 0
    pq = [(0,0)]
    gs = list(gens)+[m]
    while pq:
        d,u = heapq.heappop(pq)
        if d > dist[u]: continue
        for g in gs:
            v = (u+g) % m; nd = d+g
            if nd < dist[v]:
                dist[v] = nd; heapq.heappush(pq,(nd,v))
    return [min(dist[r], c + ((r-c) % m)) for r in range(m)]

def invariants_general(m, gens, c):
    Ap = apery_ge(m, gens, c)
    if max(Ap) != c + m - 1: return None
    q = -(-c//m); rho = q*m - c
    # L set via bitset: elements of S below c
    # compute representable elements < c using Dijkstra distances (dist[r] = min element in class in <m,gens>)
    INF = float('inf')
    dist = [INF]*m; dist[0] = 0
    pq = [(0,0)]; gs = list(gens)+[m]
    while pq:
        d,u = heapq.heappop(pq)
        if d > dist[u]: continue
        for g in gs:
            v = (u+g) % m; nd = d+g
            if nd < dist[v]:
                dist[v] = nd; heapq.heappush(pq,(nd,v))
    mask0 = 0; L = 0
    for r in range(m):
        z = dist[r]
        while z < c:
            if z > 0: mask0 |= (1 << z)
            L += 1
            z += m
    Dmask = 0
    zs = [i for i in range(1, c) if (mask0 >> i) & 1]
    for z in zs:
        Dmask |= (mask0 << z)
    top = (Dmask >> c) & ((1 << m) - 1)
    d_q = bin(top).count('1')
    # primitives below c
    Pbelow = [z for z in zs if not ((Dmask >> z) & 1)]
    n = len(Pbelow)
    W0 = n*L - q*d_q + rho
    Phi = n*n - comb(n+q-2, q-1) if q >= 2 else 0
    return dict(m=m,c=c,q=q,rho=rho,L=L,d_q=d_q,n=n,Pbelow=Pbelow,W0=W0,Phi=Phi,G=W0-Phi)

if __name__ == '__main__':
    import sys
    best = {}
    cnt = 0
    MMAX = int(sys.argv[1]) if len(sys.argv)>1 else 14
    for m in range(3, MMAX+1):
        for x1 in range(m+1, 7*m):
            if x1 % m == 0: continue
            for x2 in range(x1+1, 7*m):
                # x2 must not be in <m,x1>
                # quick: compute <m,x1> distances
                # skip if x2 = a*m + b*x1
                ok = True
                b = 0
                while b*x1 <= x2:
                    if (x2 - b*x1) % m == 0: ok = False; break
                    b += 1
                if not ok: continue
                for q in range(4, 10):
                    for c in range(max(x2+1,(q-1)*m+1), q*m+1):
                        # conductor condition: c-1 not in <m,x1,x2>
                        # check representability of c-1 by brute Dijkstra dist
                        r = invariants_general(m, [x1,x2], c)
                        if r is None: continue
                        if r['n'] != 3: continue
                        cnt += 1
                        key = (r['q'],)
                        if key not in best or r['W0'] < best[key][0]:
                            best[key] = (r['W0'], m, x1, x2, c, r['rho'], r['G'], r['q'], r['L'], r['d_q'])
    print("cases", cnt)
    for k in sorted(best): print(k, best[k])

"""General model: W_0 = n*sum_r (q-L_r)_+ - q*#{r: L_r<=q} + rho, L_r = level of minimal <A>-element in class r."""
import heapq
from math import comb

def levels(m, gens, rho):
    """gens = list of x_i (generators besides m, all > m). Returns list L of length m (L[r] = level of w_r in <m,gens>)"""
    INF = float('inf')
    dist = [INF]*m; dist[0] = 0
    pq = [(0,0)]
    gs = list(gens)
    while pq:
        d,u = heapq.heappop(pq)
        if d > dist[u]: continue
        for g in gs:
            v = (u+g) % m; nd = d+g
            if nd < dist[v]:
                dist[v] = nd; heapq.heappush(pq,(nd,v))
    return [None if d==INF else (d + rho)//m for d in dist], dist

def W0_from_levels(m, gens, rho, q, n):
    L, dist = levels(m, gens, rho)
    S = sum(max(0, q - l) for l in L if l is not None)
    Aq = sum(1 for l in L if l is not None and l <= q)
    return n*S - q*Aq + rho, S, Aq

if __name__ == '__main__':
    import ns, random
    random.seed(3)
    tested=0; bad=0
    for trial in range(2000):
        m = random.randint(3, 24); q = random.randint(3, 8)
        ngen = random.choice([1,2])
        x1 = random.randint(m+1, max(m+2,(q-1)*m))
        gens = [x1] if ngen==1 else [x1, random.randint(x1+1, max(x1+2,(q-1)*m))]
        c = random.randint(max(gens[-1]+1,(q-1)*m+1), q*m)
        if gens[0] % m == 0: continue
        rho = q*m - c
        try:
            r = ns.invariants(m, gens, c)
        except ValueError:
            continue
        n = r['n']
        W0m, S, Aq = W0_from_levels(m, gens, rho, q, n)
        tested += 1
        if W0m != r['W0']:
            bad += 1
            if bad < 8: print("MISMATCH", m, gens, c, q, rho, n, r['W0'], W0m)
    print("tested", tested, "bad", bad)
    # known example
    print(ns.invariants(19,[26,27],90)['W0'], W0_from_levels(19,[26,27],5,5,3)[0])

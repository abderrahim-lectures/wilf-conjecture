"""Search min W_0 over valid semigroups with n generators below c, using the exact model."""
import random, heapq
from math import comb, gcd

def wvec(m, gens):
    INF = float('inf')
    dist = [INF]*m; dist[0] = 0
    pq = [(0,0)]
    while pq:
        d,u = heapq.heappop(pq)
        if d > dist[u]: continue
        for g in gens:
            v = (u+g) % m; nd = d+g
            if nd < dist[v]:
                dist[v] = nd; heapq.heappush(pq,(nd,v))
    return dist

def valid(m, gens, rho, q):
    """check S = <m,gens> u [c,inf), c=qm-rho: conductor, gens primitive, all < c"""
    c = q*m - rho
    if any(g >= c or g <= m or g % m == 0 for g in gens): return False
    dist = wvec(m, list(gens)+[m])
    # conductor: c-1 not in <m,gens>
    t = c-1
    if dist[t % m] <= t: return False
    # primitives: each g not in <m, other gens>
    for i,g in enumerate(gens):
        others = [m] + [h for j,h in enumerate(gens) if j != i]
        d2 = wvec(m, others)
        if d2[g % m] <= g: return False
    return True

def W0(m, gens, rho, q, n):
    dist = wvec(m, list(gens))  # Ap of <m,gens> (classes hit)
    S = 0; Aq = 0
    for d in dist:
        if d == float('inf'): continue
        l = (d + rho)//m
        if l <= q: Aq += 1
        if l < q: S += q - l
    return n*S - q*Aq + rho

def Phi(n,q): return n*n - comb(n+q-2, q-1)

if __name__ == '__main__':
    random.seed(20240620)
    res = {}
    for ngen in [2,3,4]:
        n = ngen+1
        for trial in range(30000):
            q = random.randint(4, 11)
            m = random.randint(6, 45)
            rho = random.randint(0, m-1)
            c = q*m - rho
            if c <= m + ngen + 2: continue
            # generate levels pattern: choose k_i in 1..q-2 or q-1
            ks = sorted(random.randint(1, min(q-1, 4)) for _ in range(ngen))
            gens = []
            ok = True
            for k in ks:
                lo = k*m - rho; hi = (k+1)*m - rho
                lo = max(lo, m+1); hi = min(hi, c-1)
                if hi <= lo: ok = False; break
                gens.append(random.randint(lo, hi-1))
            if not ok: continue
            gens = sorted(set(gens))
            if len(gens) != ngen: continue
            if not valid(m, gens, rho, q): continue
            w = W0(m, gens, rho, q, n)
            key = (n, q)
            if key not in res or w < res[key][0]:
                res[key] = (w, m, gens, rho, q, Phi(n,q))
    for k in sorted(res): print(k, res[k])

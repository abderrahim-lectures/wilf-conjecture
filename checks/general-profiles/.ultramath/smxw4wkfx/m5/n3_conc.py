import random
from math import comb
import heapq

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

def W0_from_dist(dist, m, rho, q, n):
    S = 0; Aq = 0
    for d in dist:
        if d == float('inf'): continue
        l = (d + rho)//m
        if l <= q: Aq += 1
        if l < q: S += q - l
    return n*S - q*Aq + rho

def Phi(n,q): return n*n - comb(n+q-2, q-1)

random.seed(11)
best = {}
NEG = []
for trial in range(60000):
    m = random.randint(6, 40)
    q = random.randint(4, 12)
    rho = random.randint(0, m-1)
    c = q*m - rho
    # concentrated-ish: x_i just above m
    hi = min(c-1, int(2.2*m))
    if hi <= m+2: continue
    x1 = random.randint(m+1, hi-1)
    x2 = random.randint(x1+1, hi)
    if x1 % m == 0: continue
    dist = wvec(m, [x1,x2])
    w = W0_from_dist(dist, m, rho, q, 3)
    key = q
    if key not in best or w < best[key][0]:
        best[key] = (w, m, [x1,x2], rho, Phi(3,q))
    if w < 0: NEG.append((w, m, [x1,x2], rho, q))
print("negative count", len(NEG))
for k in sorted(best): print(k, best[k])
print("most negative:", sorted(NEG)[:10])

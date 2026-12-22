"""Random sample: n=3 semigroups S=<m,a,b> U [c,inf) at q=8..11, check G_q = W_0 - Phi_q(3)
and the strong gap W_0 - rho - Phi_q(3)."""
import sys, heapq, random
sys.path.insert(0,'scripts')
from core import inv

def apery_gens(gens, m):
    dist = {0: 0}; pq = [(0,0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d > dist.get(r, 10**18): continue
        for g in gens:
            nr = (r + g) % m; nd = d + g
            if nd < dist.get(nr, 10**18):
                dist[nr] = nd; heapq.heappush(pq, (nd, nr))
    return [dist.get(r, 10**18) for r in range(m)]

def phi3(q): return 9 - q*(q+1)//2

random.seed(7)
for q0 in [8, 9, 10, 11]:
    best = None; bestS = None; cnt = 0
    for it in range(4000):
        m = random.randint(q0, 60)
        rho = random.randint(0, m-1)
        c = q0*m - rho
        lo = m + 1; hi = c - 1
        if hi <= lo + 1: continue
        a = random.randint(lo, min(hi, lo + m)); b = random.randint(a+1, min(hi, a + m))
        if b >= c: continue
        w1 = apery_gens([m, a, b], m)
        w = [0] + [min(w1[r], c + ((r - c) % m)) for r in range(1, m)]
        if any(v >= 10**17 for v in w): continue
        x = tuple((w[r]-r)//m for r in range(1, m))
        iv = inv(m, x)
        if iv is None or iv['q'] != q0 or iv['n'] != 3: continue
        cnt += 1
        g = iv['W0'] - phi3(q0); gs = g - iv['rho']
        if best is None or g < best[0]: best = (g, m, a, b, rho, tuple(iv['p'][1:q0]))
        if bestS is None or gs < bestS[0]: bestS = (gs, m, a, b, rho, tuple(iv['p'][1:q0]))
    print(f"q={q0}: {cnt} n=3 samples; min G_q = {best[0] if best else None}; min strong gap = {bestS[0] if bestS else None}")
    if bestS: print("    strong-min at m,a,b,rho =", bestS[1:5])

"""Random search: concentrated n=3 semigroups S=<m,a,b> U [c,inf), q>=8, larger m.
Check strong gap W_0 - rho - Phi_q(3) and ordinary gap."""
import sys, heapq, random
sys.path.insert(0,'scripts')
from core import inv, phi
from math import gcd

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

random.seed(12345)
for q0 in [8, 9, 10, 11, 12]:
    mins = None; minsS = None; cnt = 0
    for it in range(40000):
        m = random.randint(q0, 400)
        rho = random.randint(0, m-1)
        c = q0*m - rho
        lo = m; hi = min(2*m - rho, c) - 1
        if hi <= lo: continue
        a = random.randint(lo+1, hi); b = random.randint(lo+1, hi)
        if a == b: continue
        # Ap(<m,a,b>)
        w1 = apery_gens([m, a, b], m)
        w = [min(w1[r], c + ((r - c) % m)) if r != 0 else 0 for r in range(m)]
        if any(v >= 10**17 for v in w): continue
        x = tuple((w[r]-r)//m for r in range(1, m))
        iv = inv(m, x)
        if iv is None: continue
        if iv['q'] != q0: continue
        if tuple(iv['p'][1:q0]) != (3,) + (0,)*(q0-2): continue
        cnt += 1
        g = iv['W0'] - phi(q0, 3); gs = g - iv['rho']
        if mins is None or g < mins[0]: mins = (g, m, a, b, rho, tuple(iv['alpha']))
        if minsS is None or gs < minsS[0]: minsS = (gs, m, a, b, rho, tuple(iv['alpha']))
    print(f"q={q0}: {cnt} samples; min ordinary gap {mins[0] if mins else None}; min strong gap {minsS[0] if minsS else None}")
    if minsS: print("    strong-min:", minsS[1:5], minsS[5])

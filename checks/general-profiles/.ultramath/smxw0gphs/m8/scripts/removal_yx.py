import sys
sys.path.insert(0,'scripts')
from core import gen_kunz, inv, phi
import heapq

def apery_of_gens(gens):
    m = min(gens)
    dist = {0: 0}; pq = [(0,0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d > dist.get(r, 10**18): continue
        for g in gens:
            nr = (r + g) % m; nd = d + g
            if nd < dist.get(nr, 10**18):
                dist[nr] = nd; heapq.heappush(pq, (nd, nr))
    return [dist[r] for r in range(m)]

def inv_gens(gens, m):
    Ap = apery_of_gens(sorted(set(gens)))
    return inv(m, tuple((Ap[i]-i)//m for i in range(1, m)))

for q0, mmax in [(6, 10), (7, 10)]:
    worse = []
    tot = 0
    for m in range(3, mmax+1):
        for xx in gen_kunz(m, q0, depth=q0):
            iv = inv(m, xx)
            P = iv['P']; c = iv['c']; n = iv['n']; rho = iv['rho']; L = iv['Lsize']; dq = iv['d_q']
            if n < 2 or iv['p'][q0-1] != 0: continue      # p_{q-1} = 0
            for a in P:
                if a >= c or a == m: continue
                iv2 = inv_gens([b for b in P if b != a] + list(range(c, c+m)), m)
                if iv2 is None: continue
                x = L - iv2['Lsize']; y = dq - iv2['d_q']
                tot += 1
                if y > x: worse.append((y - x, m, n, x, y, tuple(iv['p'][1:q0]), (a+rho)//m))
    worse.sort(reverse=True)
    print(f"q={q0} (p_{{q-1}}=0), {tot} removals; cases with y>x: {len(worse)}")
    for w in worse[:6]: print("   ", w)

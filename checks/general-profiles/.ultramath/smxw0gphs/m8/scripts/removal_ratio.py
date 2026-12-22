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

worst = []
for m in range(3, 11):
    for xx in gen_kunz(m, 6, depth=6):
        iv = inv(m, xx)
        P = iv['P']; c = iv['c']; n = iv['n']; rho = iv['rho']; L = iv['Lsize']; dq = iv['d_q']
        if n < 2: continue
        for a in P:
            if a >= c or a == m: continue
            iv2 = inv_gens([b for b in P if b != a] + list(range(c, c+m)), m)
            if iv2 is None: continue
            x = L - iv2['Lsize']; y = dq - iv2['d_q']
            if x > 0 and y/x > 1.5:
                worst.append((y/x, m, n, x, y, L, tuple(iv['p'][1:6]), (a+rho)//m, iv2['p'][6], iv['p'][6]))
worst.sort(reverse=True)
print(len(worst), "cases with y/x > 1.5")
for w in worst[:10]: print("  y/x=%.2f m=%d n=%d x=%d y=%d L=%d prof=%s lvl=%d pq'=%d pq=%d" % w)

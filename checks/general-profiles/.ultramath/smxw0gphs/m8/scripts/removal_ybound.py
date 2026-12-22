import sys
sys.path.insert(0,'scripts')
from core import gen_kunz, inv, phi
from collections import defaultdict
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

def run(q0, mmax):
    maxy = defaultdict(int); arg = {}
    for m in range(3, mmax+1):
        for xx in gen_kunz(m, q0, depth=q0):
            iv = inv(m, xx)
            P = iv['P']; c = iv['c']; n = iv['n']; rho = iv['rho']; L = iv['Lsize']; dq = iv['d_q']
            if n < 2: continue
            for a in P:
                if a >= c or a == m: continue
                iv2 = inv_gens([b for b in P if b != a] + list(range(c, c+m)), m)
                if iv2 is None: continue
                y = dq - iv2['d_q']
                if y > maxy[n]:
                    maxy[n] = y; arg[n] = (m, iv['p'][q0], (a+rho)//m, tuple(iv['p'][1:q0]), L, L - iv2['Lsize'], iv2['p'][q0])
    print(f"q={q0}: max y by n:")
    for n in sorted(maxy): print(f"   n={n:2d} maxy={maxy[n]:3d}  (n-1={n-1}, n={n})  example m,pq,lvl,prof,L,x,pq'={arg[n]}")
run(6, 10)
run(7, 10)

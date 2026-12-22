"""Single-generator removal, split into a = m vs a != m; record margins and x,y."""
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

def test(q0, mmax):
    res = defaultdict(lambda: dict(n=0, bad=0, minmargin=10**9, x0=0))
    for m in range(3, mmax+1):
        for xx in gen_kunz(m, q0, depth=q0):
            iv = inv(m, xx)
            P = iv['P']; c = iv['c']; n = iv['n']; rho = iv['rho']; L = iv['Lsize']; dq = iv['d_q']
            if n < 2: continue
            for a in P:
                if a >= c: continue
                kind = 'a=m' if a == m else 'a!=m'
                iv2 = inv_gens([b for b in P if b != a] + list(range(c, c+m)), m)
                if iv2 is None or iv2['c'] != c or iv2['q'] != q0 or iv2['rho'] != rho:
                    res[kind]['bad'] += 1; continue
                # profile must be p with one entry decreased, n' = n-1
                prof1 = list(iv['p'][1:q0]); prof2 = list(iv2['p'][1:q0])
                j = (a + rho)//m
                prof2[j-1] += 1
                okprof = (prof2 == prof1 and iv2['n'] == n-1)
                margin = (iv['W0'] - iv2['W0']) - (phi(q0, n) - phi(q0, n-1))
                res[kind]['n'] += 1
                res[kind]['x0'] += (L - iv2['Lsize'])
                if not okprof: res[kind]['bad'] += 1
                if margin < res[kind]['minmargin']: res[kind]['minmargin'] = margin
                if margin < 0: res[kind]['bad'] += 1
    print(f"q={q0} m<={mmax}:", dict(res))

test(6, 11)
test(7, 10)

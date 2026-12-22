"""Test the 'remove a level-1 generator' reduction at q=6.

S' = <P \ {a}> U [c, inf)  for a in P_1 \ {m}.
Check: profile(S') = (p_1-1, p_2, ..., p_5) and
       W_0(S) - W_0(S') >= Phi_6(n) - Phi_6(n-1).
"""
import sys, heapq
sys.path.insert(0,'scripts')
from core import gen_kunz, inv, phi
from math import comb
from itertools import combinations

def apery_of_gens(gens):
    m = min(gens)
    dist = {0: 0}
    pq = [(0,0)]
    while pq:
        d, r = heapq.heappop(pq)
        if d > dist.get(r, 10**18): continue
        for g in gens:
            nr = (r + g) % m; nd = d + g
            if nd < dist.get(nr, 10**18):
                dist[nr] = nd; heapq.heappush(pq, (nd, nr))
    return [dist[r] for r in range(m)]

def inv_from_gens(gens):
    gens = sorted(set(gens))
    Ap = apery_of_gens(gens)
    return inv(len(gens) and gens[0], tuple((Ap[i]-i)//gens[0] for i in range(1, gens[0])))

stats = dict(tested=0, ok=0, bad=0, bad_examples=[])
for m in range(3, 11):
    for x in gen_kunz(m, 6, depth=6):
        iv = inv(m, x)
        p = iv['p']
        if p[1] < 2: continue                      # need p_1 >= 2
        P = iv['P']; c = iv['c']; n = iv['n']
        lvl = lambda b: (b + iv['rho'])//m
        P1 = [b for b in P if b != m and lvl(b) == 1]
        assert len(P1) == p[1]-1
        stats['tested'] += 1
        works = False
        for a in P1:
            gens2 = [b for b in P if b != a] + list(range(c, c+m))
            iv2 = inv_from_gens(gens2)
            if iv2 is None: continue
            # check same m, c, q, rho and profile with p_1 reduced by 1
            if not (iv2['c'] == c and iv2['q'] == 6 and iv2['rho'] == iv['rho']): continue
            prof2 = tuple(iv2['p'][1:6])
            prof1 = tuple(p[1:6])
            if prof2 != (prof1[0]-1,)+prof1[1:]: continue
            need = phi(6, n) - phi(6, n-1)       # W_0(S) - W_0(S') >= need  (need is negative)
            if iv['W0'] - iv2['W0'] >= need:
                works = True
                break
        if works: stats['ok'] += 1
        else:
            stats['bad'] += 1
            if len(stats['bad_examples']) < 8:
                stats['bad_examples'].append((m, x, tuple(p[1:6]), n, iv['W0'], iv['rho']))
print(stats['tested'], 'with p1>=2:', stats['ok'], 'ok', stats['bad'], 'bad')
for e in stats['bad_examples']: print('  bad:', e)

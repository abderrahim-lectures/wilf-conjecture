"""Exact witness: strong concentrated form W_0 - rho >= Phi_q(3) fails at (q,n)=(8,3)."""
import sys, heapq
sys.path.insert(0,'scripts')
from core import inv, phi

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

m, a, b, rho = 59, 62, 67, 53
q0 = 8
c = q0*m - rho
w1 = apery_gens([m, a, b], m)
w = [0] + [min(w1[r], c + ((r - c) % m)) for r in range(1, m)]
x = tuple((w[r]-r)//m for r in range(1, m))
iv = inv(m, x)
print("m,a,b,rho,c =", m, a, b, rho, c)
print("q =", iv['q'], "n =", iv['n'], "profile =", tuple(iv['p'][1:q0]))
print("alpha =", tuple(iv['alpha']))
print("|L| =", iv['Lsize'], "d_q =", iv['d_q'], "W_0 =", iv['W0'])
print("Phi_8(3) =", phi(8,3))
print("ordinary gap G_8 = W_0 - Phi_8(3) =", iv['W0'] - phi(8,3))
print("strong gap W_0 - rho - Phi_8(3) =", iv['W0'] - rho - phi(8,3))

#!/usr/bin/env python3
"""Independent exact verifier of the support-{1,2} W_0<0 refutation (Task 2).

Verifies from the definitions (Python integers only):
  * minimal witness S = <14,36,37> U [98,inf): q=7, rho=0, n=3,
    profile (1,2,0^4), |L|=23, p_7=4, d_7=10, W_0=-1, W=63;
  * q=7 family S_{b,m} = <m, 2m+m/2+4^(t-1) (t=1..b)> U [7m,inf),
    m=2(3*4^(b-1)+1), b=2,3,4: support {1,2}, p_2=b>=1, W_0=-C(b+1,3)<0.
"""
import heapq
from math import comb

def apery(m, gens, c):
    INF = 10**40
    dist = [INF]*m; dist[0] = 0
    pq = [(0, 0)]
    gs = sorted(set(g for g in gens if g % m))
    while pq:
        d, u = heapq.heappop(pq)
        if d != dist[u]: continue
        for g in gs:
            v = (u + g) % m; nd = d + g
            if nd < dist[v]:
                dist[v] = nd; heapq.heappush(pq, (nd, v))
    return [min(dist[i], c + ((i - c) % m)) for i in range(m)]

def verify(m, gens, c, label):
    w = apery(m, gens, c)
    def inS(x):
        return x >= 0 and x >= w[x % m]
    assert inS(c) and not inS(c - 1)
    assert min(x for x in range(1, c + m) if inS(x)) == m
    q = (c + m - 1) // m
    rho = q*m - c
    Lset = [x for x in range(c) if inS(x)]
    L = len(Lset)
    Spos = set(Lset); Spos.discard(0); Spos |= set(range(c, c + m))
    def prim(x):
        return not any((x - y) in Spos for y in Spos if 0 < y <= x // 2)
    P_below = [x for x in Lset if x > 0 and prim(x)]
    n = len(P_below)
    p = [0]*(q+1)
    for x in P_below:
        j = (x + rho)//m
        assert 1 <= j <= q-1
        p[j] += 1
    p_q = sum(1 for x in range(c, c+m) if prim(x))
    d_q = sum(1 for x in range(c, c+m) if any((x - y) in Spos for y in Spos if 0 < y <= x // 2))
    assert d_q == m - p_q
    e = n + p_q
    W0 = n*L - q*d_q + rho
    W = e*L - c
    support12 = all(p[j] == 0 for j in range(3, q)) and p[2] >= 1
    assert support12 and W0 < 0 and W >= 0
    print('%s: m=%d c=%d q=%d rho=%d n=%d profile=%s |L|=%d p_q=%d d_q=%d W0=%d W=%d' % (
        label, m, c, q, rho, n, tuple(p[1:q]), L, p_q, d_q, W0, W))
    return W0

def main():
    verify(14, [14, 36, 37], 98, 'minimal witness')
    for b in (2, 3, 4):
        m = 2*(3*4**(b-1) + 1)
        gens = [m] + [2*m + m//2 + 4**(t-1) for t in range(1, b+1)]
        W0 = verify(m, gens, 7*m, 'family b=%d' % b)
        assert W0 == -comb(b+1, 3)
    print('SUPPORT-{1,2} W_0<0 REFUTATION VERIFIED EXACTLY')

if __name__ == '__main__':
    main()

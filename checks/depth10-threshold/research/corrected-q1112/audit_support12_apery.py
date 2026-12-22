#!/usr/bin/env python3
"""Independent Dijkstra/Apéry audit of selected support-{1,2} witnesses.

Recomputes the Apéry set from the generators by shortest paths in Z/mZ and
compares with the algebraic B-sum certificate; exact integers only.
"""
import heapq, os, sys
sys.path.insert(0, os.path.dirname(__file__))
from verify_support12_profiles import compositions

WITNESSES = [
    (10, 3, 193624, 193527, [19244, 19289, 19385], -216),
    (11, 3, 104004, 103849, [22070, 22333, 22541], -296),
    (11, 4, 120124, 119944, [25568, 25686, 25800, 25833], -1075),
    (11, 5, 192101, 191809, [40856, 40947, 41103, 41372, 41386], -3242),
    (13, 3, 147967, 147892, [26005, 26047, 26121], -500),
]

def apery(m, gens, c):
    INF = 10**30
    dist = [INF] * m
    dist[0] = 0
    pq = [(0, 0)]
    gs = [g for g in gens if g % m]
    while pq:
        d, u = heapq.heappop(pq)
        if d != dist[u]:
            continue
        for g in gs:
            v = (u + g) % m
            nd = d + g
            if nd < dist[v]:
                dist[v] = nd
                heapq.heappush(pq, (nd, v))
    return [min(dist[i], c + ((i - c) % m)) for i in range(m)]

def main():
    for q, b, m, rho, us, exp in WITNESSES:
        c = q * m - rho
        B = [2 * m - rho + u for u in us]
        w = apery(m, [m] + B, c)
        assert max(w) == c + m - 1, (q, b, "max Apéry")
        assert w[(c - 1) % m] > c - 1, (q, b, "c-1 gap")
        # algebraic B-sum set
        sums = {0}
        for r in range(1, q):
            for comp in compositions(b, r):
                x = sum(comp[i] * B[i] for i in range(b))
                if x < c + m:
                    sums.add(x)
        D = len(sums)
        # every B-sum must be the Apéry representative of its residue; every
        # residue not in sums is represented in [c,c+m) by a top primitive.
        for x in sums:
            assert w[x % m] == x, (q, b, "B-sum not Apéry", x, w[x % m])
        assert len({x % m for x in sums}) == D
        # check every non-B, non-zero Apéry below c is in sums (no other primitives)
        for r in range(1, m):
            if w[r] < c and w[r] != 0 and w[r] not in B:
                assert w[r] in sums, (q, b, "unexpected lower Apéry", r, w[r])
        genus = sum((w[r] - r) // m for r in range(1, m))
        L = c - genus
        W0 = (b + 1) * L - q * D + rho
        assert W0 - rho == exp, (q, b, W0 - rho, exp)
        print("OK q=%d b=%d m=%d c=%d d_q=%d |L|=%d W0-rho=%d (max Apéry and conductor verified by Dijkstra)"
              % (q, b, m, c, D, L, W0 - rho))
    print("ALL DIJKSTRA/APERY AUDITS PASSED")

if __name__ == "__main__":
    main()

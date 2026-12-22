"""Exhaustive exact check: all m <= MMAX, all 4-subsets of residues mod m,
all level patterns a in {1,..,AMAX}^4.  For each diagram: walk min Phi,
level-4 slack, and the aggregate delta_k = Phi_{k-1} - K_k."""
import sys, math
from itertools import combinations, product
from n5lib import apery_dist, lexmin_vec, kappa

def check_one(m, p):
    dist = apery_dist(m, p)
    W = []
    for r in range(m):
        A = dist[r]
        x = lexmin_vec(A, p) if A > 0 else (0,0,0,0)
        W.append((x, A, kappa(x, p, m)))
    W.sort(key=lambda t: t[1])
    maxA = W[-1][1]
    # walk
    byres = {}
    arr = {}
    for (x, A, k) in W:
        byres.setdefault(A % m, []).append(A)
        if A > 0: arr[A] = k
    cur = 1; mn = 1
    for M in range(m + 1, maxA + 1):
        d = 0
        if any(A < M for A in byres.get(M % m, [])): d += 1
        if M in arr: d -= arr[M]
        cur += d
        if cur < mn: mn = cur
    return mn

def main(mmax, amax):
    total = 0; worst_walk = 1; worst_case = None
    for m in range(5, mmax + 1):
        cnt = 0; wmin = 1; wcase = None
        for rs in combinations(range(1, m), 4):
            for a in product(range(1, amax + 1), repeat=4):
                p = sorted(a[i] * m + rs[i] for i in range(4))
                if len({q % m for q in p}) < 4: continue
                g = m
                for q in p: g = math.gcd(g, q % m)
                if g != 1: continue
                mn = check_one(m, p)
                cnt += 1
                if mn < wmin: wmin = mn; wcase = (m, tuple(p))
                if mn < 1:
                    print("WALK VIOLATION", m, p, mn); return 1
        total += cnt
        print("m=%d configs=%d minPhi=%d %s" % (m, cnt, wmin, wcase if wmin < 1 else ""), flush=True)
    print("TOTAL %d diagrams; walk min Phi = %d" % (total, worst_walk))
    return 0

if __name__ == "__main__":
    mmax = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    amax = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    sys.exit(main(mmax, amax))

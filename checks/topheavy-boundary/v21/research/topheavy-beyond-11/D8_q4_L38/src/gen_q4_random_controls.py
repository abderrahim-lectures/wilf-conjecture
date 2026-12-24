#!/usr/bin/env python3
"""Random larger-multiplicity q=4 positive controls (exact, fixed seed).

Generates numerical semigroups from random generator sets m plus 2..5 values
in {m+1,...,2m-1}, computes the Apéry set by exact integer Dijkstra, keeps
depth q=4 semigroups, and converts them to exact 16-field signature rows.
Deterministic: Python random.seed(12345), at most 200000 trials, target 500
distinct rows, sorted output.  Exact integer arithmetic only.
"""
import hashlib, heapq, math, random, sys, time


def apery(m, gens):
    INF = 10**9
    d = [INF] * m
    d[0] = 0
    pq = [(0, 0)]
    while pq:
        dist, r = heapq.heappop(pq)
        if dist != d[r]:
            continue
        for g in gens:
            nr = (r + g) % m
            nd = dist + g
            if nd < d[nr]:
                d[nr] = nd
                heapq.heappush(pq, (nd, nr))
    return d


def row_from_gens(m, gens):
    d = apery(m, gens)
    if any(x >= 10**9 for x in d):
        return None
    c = max(d) - m + 1
    q = (c + m - 1) // m
    if q != 4:
        return None
    def inS(n):
        return n >= 0 and (n == 0 or n >= d[n % m])
    if inS(c - 1):
        raise RuntimeError('bad conductor')
    maxp = c + m - 1
    P = []
    for s in range(m, maxp + 1):
        if not inS(s):
            continue
        prim = True
        for a in range(m, s // 2 + 1):
            if inS(a) and inS(s - a):
                prim = False
                break
        if prim:
            P.append(s)
    e = len(P)
    L = sum(1 for x in range(c) if inS(x))
    n = sum(1 for p in P if p < c)
    rho = q * m - c
    X = set(d)
    alpha = [0] * (q + 1)
    alpha[0] = 1
    for j in range(1, q):
        lo = j * m - rho
        hi = (j + 1) * m - rho
        alpha[j] = sum(1 for x in X if lo <= x < hi)
    lo = q * m - rho
    hi = (q + 1) * m - rho
    alpha[q] = sum(1 for x in X if lo <= x < hi and x not in P)
    plev = [0] * (q + 1)
    for j in range(1, q):
        lo = j * m - rho
        hi = (j + 1) * m - rho
        plev[j] = sum(1 for x in P if lo <= x < hi)
    pq = sum(1 for x in P if q * m - rho <= x < (q + 1) * m - rho)
    H = 1 + sum(alpha[1:q])
    D = H - n
    delta = sum((q - 1 - i) * alpha[i] for i in range(1, q - 1))
    row = [L] + alpha[1:q] + [plev[j] for j in range(2, q)] + \
          [n, D, delta, alpha[q], pq, m, e, rho, 0, 0]
    W0 = n * L - q * (m - pq) + rho
    W = e * L - c
    if W != W0 + pq * (L - q):
        raise RuntimeError('W identity failed')
    if m != H + alpha[q] + pq:
        raise RuntimeError('m identity failed')
    return tuple(row)


def main():
    outpath = sys.argv[1] if len(sys.argv) > 1 else 'data/q4_controls_random_m11_40.txt'
    random.seed(12345)
    rows = set()
    trials = 0
    t0 = time.time()
    while len(rows) < 500 and trials < 200000:
        trials += 1
        m = random.randint(11, 40)
        k = random.randint(2, 5)
        gens = [m + random.randint(1, m - 1) for _ in range(k)]
        if math.gcd(m, *[g % m for g in gens]) != 1:
            continue
        row = row_from_gens(m, gens)
        if row is not None:
            rows.add(row)
    rows = sorted(rows)
    with open(outpath, 'w') as f:
        for r in rows:
            f.write(' '.join(map(str, r)) + '\n')
    h = hashlib.sha256(open(outpath, 'rb').read()).hexdigest()
    print(f'RANDOM_CONTROLS unique_rows={len(rows)} trials={trials} '
          f'sha256={h} time={time.time()-t0:.1f}s')
    return 0


if __name__ == '__main__':
    sys.exit(main())

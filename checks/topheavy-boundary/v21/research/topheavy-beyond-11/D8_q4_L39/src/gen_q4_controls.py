#!/usr/bin/env python3
"""Exhaustive q=4 positive controls: all numerical semigroups of multiplicity
m=5..10 with depth q=4, converted to exact signature rows.

Exact integer arithmetic only.  Kunz coordinates k_r in {1,2,3,4} with max=4
correspond exactly to depth q=4 (Apery w_r = r + m*k_r, conductor c =
max(w)-m+1, q = ceil(c/m) = 4).  The row format matches the accepted
enumerator:
  L, alpha_1..alpha_{q-1}, p_2..p_{q-1}, n, D, delta, alpha_q, p_q, m, e, rho, 0, 0
Rows are deduplicated and sorted; each row is realizable by construction.
"""
from itertools import product
from math import comb
import hashlib, sys, time


def check_kunz(m, xs):
    for i in range(1, m):
        xi = xs[i - 1]
        for j in range(1, m):
            s = xi + xs[j - 1]
            if i + j < m:
                if s < xs[i + j - 1]:
                    return False
            elif i + j > m:
                if s + 1 < xs[i + j - m - 1]:
                    return False
    return True


def row_from_kunz(m, xs):
    w = [0] + [r + m * xs[r - 1] for r in range(1, m)]
    maxw = max(w)
    c = maxw - m + 1
    q = (c + m - 1) // m
    if q != 4:
        return None
    # membership: positive n in S iff n >= w[n%m]
    def inS(n):
        return n >= 0 and (n == 0 or n >= w[n % m])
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
    # correctness of q=4 and c: c is conductor (w_r<=c+m-1, c-1 not in S)
    if inS(c - 1):
        raise RuntimeError('bad conductor')
    X = set(w)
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
    # exact identity cross-check
    W0 = n * L - q * (m - pq) + rho
    W = e * L - c
    if W != W0 + pq * (L - q):
        raise RuntimeError('W identity failed')
    return tuple(row)


def main():
    outpath = sys.argv[1] if len(sys.argv) > 1 else 'data/q4_controls_exhaustive_m5_m10.txt'
    maxm = int(sys.argv[2]) if len(sys.argv) > 2 else 10
    rows = set()
    t0 = time.time()
    for m in range(5, maxm + 1):
        for xs in product(range(1, 5), repeat=m - 1):
            if max(xs) != 4:
                continue
            if not check_kunz(m, xs):
                continue
            row = row_from_kunz(m, xs)
            if row is not None:
                rows.add(row)
    rows = sorted(rows)
    with open(outpath, 'w') as f:
        for r in rows:
            f.write(' '.join(map(str, r)) + '\n')
    h = hashlib.sha256(open(outpath, 'rb').read()).hexdigest()
    print(f'CONTROLS m=5..{maxm} unique_rows={len(rows)} sha256={h} time={time.time()-t0:.1f}s')
    return 0


if __name__ == '__main__':
    sys.exit(main())

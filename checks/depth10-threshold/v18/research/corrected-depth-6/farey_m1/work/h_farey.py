#!/usr/bin/env python3
"""Exact integer computation of H(q,n)=min_beta G_beta(q,n) via Farey
midpoints of order q.  All arithmetic is Python int / exact rationals
represented by integer pairs; no floating point."""
import sys, os, json
from math import comb

def farey_sequence(N):
    a, b, c, d = 0, 1, 1, N
    res = [(a, b)]
    while c <= N:
        k = (N + b) // d
        a, b, c, d = c, d, k * c - a, k * d - b
        res.append((a, b))
    return res

def G_mid(q, n, a1, b1, a2, b2):
    # beta = midpoint (a1/b1 + a2/b2)/2 = P/Q
    P = a1 * b2 + a2 * b1
    Q = 2 * b1 * b2
    obj = n * (n - 1) * (q - 2)
    for r in range(2, q + 1):
        j = 1 + ((P + Q) * r) // Q
        if j <= q:
            obj += (n * (q - j) - q) * comb(n + r - 2, r)
    return obj

def unit_fraction_in(a, b, q):
    # check if any 1/k (k>=1) lies in [a/b_left, b/b_right]
    # here a,b are Fraction-like? we'll pass numerator/den pairs
    pass

def H_cell(q, n, fs=None):
    if fs is None:
        fs = farey_sequence(q)
    best = None; bestint = None
    for i in range(len(fs) - 1):
        a1, b1 = fs[i]; a2, b2 = fs[i + 1]
        v = G_mid(q, n, a1, b1, a2, b2)
        if best is None or v < best:
            best = v; bestint = (a1, b1, a2, b2)
    return best, bestint

def has_unit_fraction(a1, b1, a2, b2, q):
    # closed interval [a1/b1, a2/b2]; check 1/k in it for k>=1
    # 1/k >= a1/b1 and <= a2/b2; if a1==0 then units k>=ceil(b2/a2)...
    # just iterate k=1..q (unit fractions with denom <=q generate breakpoints;
    # 1/k with k>q is <1/q, inside (0,1/q) which is first interval)
    for k in range(1, q + 2):
        # a1/b1 <= 1/k <= a2/b2  <=> a1*k <= b1 and b2 <= a2*k
        if a1 * k <= b1 and b2 <= a2 * k:
            return k
    return None

def main():
    q0 = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    q1 = int(sys.argv[2]) if len(sys.argv) > 2 else 30
    nmax = int(sys.argv[3]) if len(sys.argv) > 3 else 12
    out = {}
    nonunit = []
    for q in range(q0, q1 + 1):
        fs = farey_sequence(q)
        row = {}
        for n in range(2, min(nmax, q + 2) + 1):
            best, bi = H_cell(q, n, fs)
            uf = has_unit_fraction(*bi, q)
            # also determine best unit-fraction value if any
            row[n] = {"H": best, "interval": [f"{bi[0]}/{bi[1]}", f"{bi[2]}/{bi[3]}"],
                      "unit_fraction_denom": uf}
            if uf is None:
                nonunit.append((q, n, best, f"{bi[0]}/{bi[1]}", f"{bi[2]}/{bi[3]}"))
        out[q] = row
        print(q, [row[n]["H"] for n in sorted(row)], flush=True)
    path = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'certs', f'H_ext_{q0}_{q1}.json')
    json.dump(out, open(path, 'w'), indent=0)
    print(f"WROTE {path}")
    print(f"NON-UNIT-FRACTION OPTIMUM CELLS in q={q0}..{q1}, n<={nmax}: {len(nonunit)}")
    for x in nonunit:
        print("  ", x)

if __name__ == '__main__':
    main()

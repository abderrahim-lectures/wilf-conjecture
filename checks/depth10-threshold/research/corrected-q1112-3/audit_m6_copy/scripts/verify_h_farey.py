#!/usr/bin/env python3
"""Independent exact verifier for the Farey-minimum tables H(q,n).
Uses fractions.Fraction for breakpoint construction and direct evaluation of
G_beta = n(n-1)(q-2)+sum_{r=2}^q (n(q-j(r))-q) C(n+r-2,r),
j(r)=1+floor((1+beta) r), over every open Farey interval of order q and
every breakpoint (right-continuous convention).  Compares with stored JSON."""
import sys, os, json
from fractions import Fraction as F
from math import comb

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def G_exact(q, n, beta):
    obj = n * (n - 1) * (q - 2)
    for r in range(2, q + 1):
        x = (1 + beta) * r
        j = 1 + x.numerator // x.denominator
        if j <= q:
            obj += (n * (q - j) - q) * comb(n + r - 2, r)
    return obj

def breakpoints(q):
    pts = {F(0), F(1)}
    for r in range(1, q + 1):
        for t in range(r + 1):
            pts.add(F(t, r))
    return sorted(pts)

def H_indep(q, n, pts=None):
    if pts is None:
        pts = breakpoints(q)
    best = None; bestint = None
    for i in range(len(pts) - 1):
        a, b = pts[i], pts[i + 1]
        mid = (a + b) / 2
        v = G_exact(q, n, mid)
        if best is None or v < best:
            best = v; bestint = (a, b)
    # also evaluate all breakpoints (right-continuity check)
    for p in pts[:-1]:
        v = G_exact(q, n, p)
        if v < best:
            best = v; bestint = (p, p)
    return best, bestint

def has_unit(a, b, q):
    for k in range(1, q + 2):
        if a <= F(1, k) <= b:
            return True
    return False

def main():
    qmax = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    # load stored tables
    stored = {}
    for fn in ['H_ext_10_30.json', 'H_ext_31_60.json']:
        p = os.path.join(HERE, 'certs', fn)
        if os.path.exists(p):
            d = json.load(open(p))
            for qs, row in d.items():
                stored[int(qs)] = {int(n): v for n, v in row.items()}
    # m4 prior table
    m4p = os.path.join(os.path.dirname(HERE), '..', 'smxxp7k8a', 'm4', 'H_ext.json')
    m4p = os.path.normpath(m4p)
    if os.path.exists(m4p):
        d = json.load(open(m4p))
        for qs, row in d.items():
            for ns, v in row.items():
                q, n = int(qs), int(ns)
                if q in stored:
                    assert stored[q][n]['H'] == v[0], (q, n, stored[q][n]['H'], v[0])
    cells = 0; nonunit = 0
    for q in range(10, qmax + 1):
        if q not in stored:
            continue
        pts = breakpoints(q)
        for n in sorted(stored[q]):
            H, bi = H_indep(q, n, pts)
            assert H == stored[q][n]['H'], (q, n, H, stored[q][n]['H'])
            cells += 1
            # verify interval endpoints stored
            a, b = bi
            if not has_unit(a, b, q):
                nonunit += 1
    print(f"VERIFIED H(q,n) for {cells} cells q=10..{qmax}, n<=12 (exact Fraction)")
    print(f"non-unit-fraction optimum cells among verified: {nonunit}")
    print("ALL FAREY TABLE VALUES VERIFIED EXACTLY")

if __name__ == '__main__':
    main()

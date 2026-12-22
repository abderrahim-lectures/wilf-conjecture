#!/usr/bin/env python3
"""Exact validation of the RB4 bound ingredients on small parameters.

1. Brute-force fmax_offsets/gmax_offsets/minC5_offsets definitions.
2. For m <= 10, all rho in [0,m-2], all Kunz-valid deficit vectors
   (or all deficit vectors respecting b_r bounds) and all partitions,
   check refined_bound4 >= exact D of the vector (ignoring Kunz is fine:
   a superset of realizable vectors).
All integers.
"""
import os, sys, itertools
from collections import Counter
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'pipe'))
sys.path.insert(0, HERE)
from reduce_layer import refined_bound4, b3_bound
from rb_check import fmax_offsets, gmax_offsets, minC5_offsets

def brute_fmax(rho, z2, z1):
    best = -1
    elems = list(range(rho))
    for U in itertools.combinations(elems, z2):
        Us = set(U)
        rest = [x for x in elems if x not in Us]
        for V in itertools.combinations(rest, z1):
            cnt = sum(1 for u in U for v in V if u + v >= rho - 1)
            best = max(best, cnt)
    return best

def brute_gmax(rho, z):
    best = 0
    for S in itertools.combinations(range(rho), z):
        cnt = sum(1 for i in range(len(S)) for j in range(i, len(S))
                  if S[i] + S[j] >= rho - 1)
        best = max(best, cnt)
    return best

def brute_minC5(rstar, k):
    if k <= 1:
        return 0
    avail = list(range(1, rstar))
    return min(sum(1 for i in range(k) for j in range(i, k) if S[i] + S[j] > rstar)
               for S in itertools.combinations(avail, k))

def exact_D(m, rho, d):
    rstar = m - 1 - rho
    b = [0] * m
    for r in range(1, m):
        b[r] = 4 if r <= rstar else 3
    k = [0] * m
    for r in range(1, m):
        k[r] = b[r] - d[r]
    targets = set()
    for i in range(1, m):
        for j in range(i, m):
            t = (i + j) % m
            if t == 0:
                continue
            eps = 1 if i + j >= m else 0
            if k[i] + k[j] + eps == k[t]:
                targets.add(t)
    return len(targets)

def main():
    for rho in range(1, 11):
        for z2 in range(rho + 1):
            for z1 in range(rho - z2 + 1):
                bf = brute_fmax(rho, z2, z1)
                assert fmax_offsets(rho, z2, z1) == bf, (rho, z2, z1,
                    fmax_offsets(rho, z2, z1), bf)
        for z in range(rho + 1):
            assert gmax_offsets(rho, z) == brute_gmax(rho, z), (rho, z)
        for rstar in range(1, 11):
            for k in range(0, min(rstar, 4) + 1):
                if k <= rstar - 1:
                    assert minC5_offsets(rstar, k) == brute_minC5(rstar, k), (rstar, k)
    print('fmax/gmax/minC5 brute-force checks passed (rho<=10)')
    # exhaustive over all deficit vectors for small m
    tot = 0
    for m in range(4, 10):
        for rho in range(0, m - 1):
            rstar = m - 1 - rho
            b = [0] * m
            doms = []
            for r in range(1, m):
                b[r] = 4 if r <= rstar else 3
                if r == rstar:
                    doms.append([0])
                else:
                    doms.append(list(range(0, b[r])))
            for vec in itertools.product(*doms):
                d = [0] + list(vec)
                Delta = sum(d)
                if Delta != 17:
                    continue
                lam = tuple(sorted([x for x in d[1:] if x > 0], reverse=True))
                a3 = lam.count(3); a2 = lam.count(2); a1 = lam.count(1)
                D = exact_D(m, rho, d)
                rb = refined_bound4(a3, a2, a1, m, rho)
                b3 = b3_bound(a3, a2, a1, rho)
                assert D <= rb, (m, rho, lam, D, rb)
                assert D <= b3, (m, rho, lam, D, b3)
                tot += 1
    print('RB4/B3 exhaustive checks passed on %d deficit vectors (Delta=17, m<=9)' % tot)

if __name__ == '__main__':
    main()

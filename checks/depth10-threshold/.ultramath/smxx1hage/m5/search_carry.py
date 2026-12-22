#!/usr/bin/env python3
"""Targeted exact search: support-{1,2}, n=3 (|B|=2), B = {2m+u1, 2m+u2},
parameterised by w = u1+rho in [0,m), Delta = u2-u1 >= 1.
Records the minimal W0 found per depth q, and any configuration with W0 < 0."""
import sys
from enum12 import analyse, Bq

def run(qmax=20, mmax=60, deltas=(1, 2), ws=None):
    best = {}
    negs = []
    cnt = 0
    for q in range(4, qmax + 1):
        for m in range(2, mmax + 1):
            for rho in range(0, m - 1):
                for w in range(0, m):
                    for d in deltas:
                        u1 = w - rho
                        u2 = u1 + d
                        rstar = m - 1 - rho
                        if u2 > rstar:
                            continue
                        cnt += 1
                        r = analyse(m, q, rho, (), (u1, u2))
                        if r is None:
                            continue
                        if q not in best or r['W0'] < best[q][0]:
                            best[q] = (r['W0'], r)
                        if r['W0'] < 0:
                            negs.append(r)
    print(f"configurations tried: {cnt}")
    print("min W0 by depth q (|B|=2 targets):")
    for q in sorted(best):
        w0, r = best[q]
        print(f"  q={q:2d}: min W0={w0:5d}  m={r['m']:3d} rho={r['rho']:3d} n={r['n']} "
              f"b={r['b']} B={r['B']}  W0-B_q(n)={w0 - Bq(q, r['n'])}")
    print("total negative:", len(negs))
    # minimal m per q among negatives
    perq = {}
    for r in negs:
        q = r['q']
        if q not in perq or (r['m'], r['W0']) < (perq[q]['m'], perq[q]['W0']):
            perq[q] = r
    print("negative examples (minimal m per q):")
    for q in sorted(perq):
        r = perq[q]
        print(f"  q={q:2d}: m={r['m']:3d} rho={r['rho']:3d} W0={r['W0']:5d} b={r['b']} B={r['B']}")
    return best, negs

if __name__ == '__main__':
    qmax = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    mmax = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    run(qmax=qmax, mmax=mmax)

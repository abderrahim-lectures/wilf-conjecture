#!/usr/bin/env python3
"""Scan for first bad (uncertified) shapes at fixed q=26 as C grows."""
import sys, time
from fast_C import stats_fast, criterion_resolves, margin_ok, candidate_shapes_all, gen_partitions_bounded, Pt_fast

def scan(Cmin, Cmax, q=26):
    t = q - 1
    for C in range(Cmin, Cmax + 1):
        s = C + 1
        Delta = q + C
        bad = []
        # Part A
        low = (t + 1) // 2
        for lam2 in range(low, t + 1):
            for lam1 in range(lam2, t + 1):
                rest = Delta - lam1 - lam2
                if rest < 0:
                    break
                for mu in gen_partitions_bounded(rest, lam2):
                    lam = (lam1, lam2) + mu
                    if Pt_fast(lam, t) <= 10:
                        continue
                    h, Ppos, Pzero, Pany = stats_fast(lam, q)
                    if Pany <= 10:
                        continue
                    if criterion_resolves(lam, q):
                        continue
                    if not margin_ok(C, q, h, Ppos, Pany):
                        bad.append(('A', lam, h, Ppos, Pany))
                        if len(bad) >= 20:
                            break
                if len(bad) >= 20: break
            if len(bad) >= 20: break
        # Part B
        if len(bad) < 20:
            for u, mu in candidate_shapes_all(s):
                if mu[0] > t:
                    continue
                lam = (t - u,) + mu
                if lam[0] <= 0 or 2 * lam[1] >= t:
                    continue
                if criterion_resolves(lam, q):
                    continue
                h, Ppos, Pzero, Pany = stats_fast(lam, q)
                if not margin_ok(C, q, h, Ppos, Pany):
                    bad.append(('B', lam, h, Ppos, Pany))
                    if len(bad) >= 20:
                        break
        print("C=%d bad=%d" % (C, len(bad)), flush=True)
        for b in bad[:5]:
            print("   ", b)
        if bad:
            break

if __name__ == '__main__':
    scan(int(sys.argv[1]), int(sys.argv[2]))

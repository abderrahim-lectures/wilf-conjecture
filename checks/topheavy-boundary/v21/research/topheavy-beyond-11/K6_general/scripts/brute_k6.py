#!/usr/bin/env python3
"""Exact brute-force enumeration of small concentrated depth-4 K=6 semigroups
from the definition S = <m> U {m+d: d in Delta} U [4m-rho, infinity).

Enumerates all m in [8, MMAX], rho in [0, min(RHOMAX, m-8)] and all
6-subsets Delta of [1, tau-2] (tau = m-rho), evaluating each with the exact
definition-based evaluator.  Outputs canonical grouped records
  GRP a2 a3 a4 rho p4 nreal
  REAL a2 a3 a4 rho p4 m U V W Delta...
Only exact Python integers are used.
"""
import sys
import os
from itertools import combinations

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from k6_eval import evaluate_concentrated_depth4

MMAX = 16
RHOMAX = 4


def brute(MMAX=MMAX, RHOMAX=RHOMAX):
    reals = []
    for m in range(8, MMAX + 1):
        for rho in range(0, min(RHOMAX, m - 8) + 1):
            tau = m - rho
            if tau - 2 < 6:
                continue
            for Delta in combinations(range(1, tau - 1), 6):
                # exact conductor filter: c-1 = 4m-rho-1 not reachable from gens
                c = 4 * m - rho
                gens = [m] + [m + d for d in Delta]
                reach = bytearray(c)
                reach[0] = 1
                for x in range(c):
                    if reach[x]:
                        for g in gens:
                            if x + g < c:
                                reach[x + g] = 1
                if reach[c - 1]:
                    continue
                r = evaluate_concentrated_depth4(m, rho, Delta)
                reals.append((r['alpha2'], r['alpha3'], r['alpha4'], rho,
                              r['p4'], m, r['U'], r['V'], r['Waux'], Delta,
                              r['W0'], r['W'], r['g']))
    return reals


def main():
    out = sys.argv[1] if len(sys.argv) > 1 else None
    reals = brute()
    groups = {}
    for rec in reals:
        a2, a3, a4, rho, p4 = rec[:5]
        groups.setdefault((a2, a3, a4, rho, p4), []).append(rec)
    lines = []
    for key in sorted(groups):
        a2, a3, a4, rho, p4 = key
        lines.append("GRP %d %d %d %d %d %d" % (a2, a3, a4, rho, p4, len(groups[key])))
        for rec in sorted(groups[key]):
            a2, a3, a4, rho, p4, m, U, V, Waux, Delta, W0, Wwilf, g = rec
            lines.append("REAL %d %d %d %d %d %d %d %d %d %s" %
                         (a2, a3, a4, rho, p4, m, U, V, Waux,
                          ",".join(map(str, Delta))))
    txt = "\n".join(lines) + "\n"
    if out:
        with open(out, "w") as f:
            f.write(txt)
    print("brute MMAX=%d RHOMAX=%d realizations=%d groups=%d" %
          (MMAX, RHOMAX, len(reals), len(groups)))
    for key in sorted(groups):
        print("  GRP", key, groups[key].__len__())
    return 0


if __name__ == "__main__":
    sys.exit(main())

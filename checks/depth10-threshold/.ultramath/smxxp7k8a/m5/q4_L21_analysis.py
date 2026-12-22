#!/usr/bin/env python3
"""Exact reduction of the open layer (q,|L|) = (4,21).

Computes the deficit-partition task list (exactly as run_layer.py), then
applies three *proved* filters to reduce the number of full-Kunz CNF tasks:

  (i)  Svoray 2026 Theorem A(3): a counterexample has n = |P cap L| >= 5,
       hence e = m-D >= 5, so D <= m-5.  Since W<0 forces D >= T with
       T = floor(m*Delta/L)+1, the task is impossible when T > m-5
       (equivalently m <= 26 here).
  (ii) Kneser divisor criterion (KDC), results/completion-pq-gapj-5.md
       eq. (3.1) (proved from Kneser's theorem; q=4 has a=b=1, r=3):
       for every divisor d | m, d < m, with (m/d) not dividing r* = m-1-rho,
       1+h >= d * (2*ceil(|L_1|/d) - 1), where |L_1| = 1 + alpha_1 = p_1
       and |L_3| = 1 + h.  Tasks violating this are impossible.
  (iii) All-profile bound W_0 >= B_4(n) (proved for q=4, in particular for
       all n).  With W_0 = 17 n - 4 D + rho and B_4(n) = min_k (4-k)(n^2
       - C(n+k-1,k)), and D = m - e, e = n + p_4, p_4 >= 0, n <= h, a
       task can only host a counterexample if some integer n in [5,h]
       satisfies T <= m-n and T <= floor((17n+rho-B_4(n))/4).

Prints exact counts and the list of residual layers; no floating point.
This script does NOT certify the remaining 8504 tasks (they are open);
it only records the exact reduction of the open q=4, |L|=21 layer.
"""
from math import comb
from lib_exact import layer_stats

Q, L = 4, 21
DELTA = L - Q

def B4(n):
    return min((4 - k) * (n * n - comb(n + k - 1, k)) for k in range(1, 5))

def kdc_ok(lam, m, rho):
    h = len(lam)
    a3 = lam.count(3)          # alpha_1 = p_1 - 1
    rstar = m - 1 - rho
    L1 = 1 + a3                # |L_1|
    L3 = 1 + h                 # |L_3|
    for d in range(1, m):
        if m % d:
            continue
        if rstar % (m // d) == 0:
            continue
        c = (L1 + d - 1) // d
        if L3 < d * (2 * c - 1):
            return False
    return True

def profile_feasible(lam, m, T, rho):
    h = len(lam)
    for n in range(5, h + 1):
        if T <= m - n and T <= (17 * n + rho - B4(n)) // 4:
            return True
    return False

def main():
    st = layer_stats(Q, L)
    rows = [r for r in st['pairs_neg'] if r[4] >= r[2]]  # B_match residual
    tot = 0
    svoray = 0
    kdc_kill = 0
    prof_kill = 0
    rem = 0
    per_part = {}
    for lam, m, T, B, Bm in rows:
        h = len(lam)
        for rho in range(m - 1):
            tot += 1
            if T > m - 5:
                svoray += 1
                continue
            if not kdc_ok(lam, m, rho):
                kdc_kill += 1
                continue
            if not profile_feasible(lam, m, T, rho):
                prof_kill += 1
                continue
            rem += 1
            per_part[lam] = per_part.get(lam, 0) + 1
    print("q=%d L=%d Delta=%d partitions=%d negpairs=%d B_match_kills=%d residual=%d"
          % (Q, L, DELTA, st['n_parts'], st['n_negpairs'], st['n_matched'], len(rows)))
    print("rho_tasks=%d" % tot)
    print("  killed_by_Svoray(T>m-5)   = %d" % svoray)
    print("  killed_by_KDC              = %d" % kdc_kill)
    print("  killed_by_B4_profile_bound = %d" % prof_kill)
    print("  remaining_open_tasks       = %d" % rem)
    print("remaining by partition:")
    for lam in sorted(per_part, key=lambda l: (-per_part[l], l)):
        print("  %-28s h=%2d  %d" % (''.join(map(str, lam)), len(lam), per_part[lam]))
    assert svoray + kdc_kill + prof_kill + rem == tot
    print("Q4_L21_REDUCTION_DONE (open layer, no counterexample certificate claimed)")

if __name__ == '__main__':
    main()

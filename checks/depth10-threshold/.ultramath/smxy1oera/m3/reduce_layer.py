#!/usr/bin/env python3
"""Exact reduction of the q=4, |L|=21 (Delta=17) layer to full-Kunz CNF tasks.

All arithmetic is exact Python integer arithmetic.  Uses only proved
necessary conditions for a counterexample; every task left over must be
settled by an exact CNF (UNSAT or empty domain).

Writes:
  results/q4_L21_tasks.jsonl   open tasks (lam,m,T,rho)
  results/q4_L21_reduction.json exact counts and hashes
"""
import os, sys, json, hashlib, pickle
from math import comb
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'pipe'))
from lib_exact import partitions, pair_data, b_match
from rb_check import fmax_offsets, gmax_offsets, minC5_offsets

Q, L = 4, 21
DELTA = L - Q

def B4(n):
    return min((4 - k) * (n * n - comb(n + k - 1, k)) for k in range(1, 5))

def kdc_ok(lam, m, rho):
    h = len(lam)
    a3 = lam.count(3)
    rstar = m - 1 - rho
    L1 = 1 + a3
    L3 = 1 + h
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
    # n = |P cap L| = 1 + h - D_{1,2} with 0 <= D_{1,2} <= h - a3,
    # hence 1 + a3 <= n <= h + 1.  (n = h+1 is attainable, D_{1,2}=0.)
    for n in range(5, h + 2):
        if T <= m - n and T <= (17 * n + rho - B4(n)) // 4:
            return True
    return False

def b3_bound(a3, a2, a1, rho):
    P5 = a3 * a2 + comb(a3 + 1, 2)
    P4 = comb(a2 + 1, 2) + a3 * a1
    best = 0
    for z2 in range(min(a2, rho) + 1):
        for z1 in range(min(a1, rho - z2) + 1):
            f = fmax_offsets(rho, z2, z1)
            if f > best:
                best = f
    return P5 + P4 + min(best, rho)

def refined_bound4(a3, a2, a1, m, rho):
    """RB with distinct-target capping at rho and z2,z1 feasibility."""
    rstar = m - 1 - rho
    P22 = a2 * (a2 + 1) // 2
    P33 = a3 * (a3 + 1) // 2
    n0 = m - 1 - (a3 + a2 + a1)
    A0 = a3 * a1 + a3 * a2
    A1 = a3 * a2 + P33
    A2 = P33
    best = 0
    for z2 in range(min(a2, rho) + 1):
        if a2 - z2 > rstar - 1:
            continue
        mc5 = minC5_offsets(rstar, a2 - z2)
        gz = gmax_offsets(rho, z2)
        for z1 in range(min(a1, rho - z2) + 1):
            if a1 - z1 > rstar - 1:
                continue
            f = fmax_offsets(rho, z2, z1)
            if f < 0:
                continue
            f = min(f, rho)
            for c in range(gz + 1):
                # c = actual number of C=3 (2,2) pairs in Z.
                # d=1 targets from them: distinct targets <= min(c, rho).
                P1 = min(c, rho) + A1
                P0 = P22 - c - mc5 + f + A0
                v = min(a1, P1) + min(a2, A2) + min(n0, P0)
                if v > best:
                    best = v
    return min(best, n0 + a1 + a2)

def main():
    outdir = os.path.join(HERE, 'results')
    os.makedirs(outdir, exist_ok=True)
    parts = list(partitions(DELTA, Q - 1))
    counts = Counter()
    rows = []
    for lam in parts:
        h, Ppos, Pany, _ = pair_data(lam, Q)
        if Pany == 0:
            continue
        m0 = max(20, h + 2)
        mmax = (Pany * L - 1) // DELTA
        for m in range(m0, mmax + 1):
            B3 = min(Pany, Ppos + m - 1 - h)
            if m * DELTA >= B3 * L:
                counts['B3_margin'] += 1
                continue
            Bm, _, _, _ = b_match(lam, Q, m)
            a3 = lam.count(3); a2 = lam.count(2); a1 = lam.count(1)
            for rho in range(0, m - 1):
                counts['rho_total'] += 1
                T = (DELTA * m + rho) // L + 1
                if Bm < T:
                    counts['B_match'] += 1
                    continue
                if T > m - 5:
                    counts['Svoray'] += 1
                    continue
                if not kdc_ok(lam, m, rho):
                    counts['KDC'] += 1
                    continue
                if not profile_feasible(lam, m, T, rho):
                    counts['B4_profile'] += 1
                    continue
                if refined_bound4(a3, a2, a1, m, rho) < T:
                    counts['RB4'] += 1
                    continue
                if b3_bound(a3, a2, a1, rho) < T:
                    counts['B3'] += 1
                    continue
                counts['open'] += 1
                rows.append({'q': Q, 'L': L, 'lam': list(lam), 'm': m,
                             'T': T, 'rho': rho})
    rows.sort(key=lambda r: (tuple(r['lam']), r['m'], r['rho']))
    taskpath = os.path.join(outdir, 'q4_L21_tasks.jsonl')
    with open(taskpath, 'w') as fh:
        for r in rows:
            fh.write(json.dumps(r, sort_keys=True) + '\n')
    hsh = hashlib.sha256(open(taskpath, 'rb').read()).hexdigest()
    meta = {'q': Q, 'L': L, 'Delta': DELTA,
            'n_partitions': len(parts), 'counts': dict(counts),
            'n_tasks': len(rows), 'tasks_sha256': hsh}
    with open(os.path.join(outdir, 'q4_L21_reduction.json'), 'w') as fh:
        json.dump(meta, fh, indent=1, sort_keys=True)
    print(json.dumps(meta, indent=1, sort_keys=True))

if __name__ == '__main__':
    main()

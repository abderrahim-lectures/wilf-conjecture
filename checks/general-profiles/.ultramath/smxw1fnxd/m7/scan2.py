#!/usr/bin/env python3
"""Scan depth-q Kunz vectors: min W0 and min slack by n."""
import sys, time
from math import comb
from collections import defaultdict
from kunz import enumerate_kunz
from scan_q import fast_invariants


def valid_fast(xs, m):
    for i in range(1, m):
        xi = xs[i - 1]
        for j in range(i, m):
            if i + j < m:
                if xi + xs[j - 1] < xs[i + j - 1]:
                    return False
            elif i + j > m:
                if xi + xs[j - 1] + 1 < xs[i + j - m - 1]:
                    return False
    return True


def scan(q, mmax, track_profiles=False):
    byn = defaultdict(lambda: dict(minW0=None, minslack=None, cnt=0))
    profiles = {}
    tot = 0
    for m in range(2, mmax + 1):
        t0 = time.time()
        vecs = enumerate_kunz(m, q, q_exact=q)
        cnt = 0
        for xs in vecs:
            if not valid_fast(xs, m):
                continue
            cnt += 1
            r = fast_invariants(xs, m, q)
            d = byn[r['n']]
            d['cnt'] += 1
            if d['minW0'] is None or r['W0'] < d['minW0']['W0']:
                d['minW0'] = r
            if d['minslack'] is None or r['slack'] < d['minslack']['slack']:
                d['minslack'] = r
            if track_profiles:
                key = (r['n'], r['p'])
                cur = profiles.get(key)
                if cur is None or r['slack'] < cur['slack']:
                    profiles[key] = r
        tot += cnt
        print(f"q={q} m={m}: {cnt} ({time.time()-t0:.1f}s)", flush=True)
    return byn, profiles, tot


if __name__ == '__main__':
    q = int(sys.argv[1]); mmax = int(sys.argv[2])
    byn, profiles, tot = scan(q, mmax)
    print("TOTAL semigroups:", tot)
    for n in sorted(byn):
        d = byn[n]
        r = d['minW0']; s = d['minslack']
        print(f"n={n} cnt={d['cnt']} minW0={r['W0']} (p={r['p']} rho={r['rho']} m={r['m']} c={r['c']} Lp={r['Lp']} Delta={r['Delta']} slack={r['slack']})")
        print(f"        minslack={s['slack']} (p={s['p']} rho={s['rho']} m={s['m']} c={s['c']} W0={s['W0']} Phi={s['Phi']} Delta={s['Delta']} Lp={s['Lp']})")

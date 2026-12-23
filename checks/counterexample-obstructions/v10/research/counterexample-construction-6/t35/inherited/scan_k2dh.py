#!/usr/bin/env python3
"""
Independent exact analytic closure of the k=2 dominance-holding branch
for sparse layers Delta = 2q + t, q >= 41, using:
  * the involution/|T| bound D <= m/2 + |T| (|T| <= 3 => W >= q + 7t > 0),
  * the order-3 coset covering bound whenever closure holds,
  * exact B3 checks only on the finite closure-failing region.

All arithmetic exact Python integers/Fractions.  No floating point.
Run: python3 scan_k2dh.py t [t ...]
"""
import sys, math
from fractions import Fraction
from functools import lru_cache
from scan_k2df import (admissible, audit_admissibility, pair_counts, p_le)

@lru_cache(maxsize=None)
def _parts_le_tuple(rem, mx):
    if rem == 0:
        return ((),)
    if rem < 0 or mx <= 0:
        return ()
    if mx > rem:
        mx = rem
    out = []
    for first in range(mx, 0, -1):
        for rest in _parts_le_tuple(rem - first, first):
            out.append((first,) + rest)
    return tuple(out)

def partitions_having_k_ge(n, k, thresh):
    """yield non-increasing partitions of n with at least k parts >= thresh."""
    if k == 0:
        for p in _parts_le_tuple(n, n):
            yield list(p)
        return
    if n < k * thresh:
        return
    def rec(rem, mx, need, cur):
        if need == 0:
            mx2 = min(mx, thresh - 1)
            for rest in _parts_le_tuple(rem, mx2):
                yield list(cur) + list(rest)
            return
        if rem < need * thresh:
            return
        if mx > rem:
            mx = rem
        for first in range(mx, thresh - 1, -1):
            cur.append(first)
            yield from rec(rem - first, first, need - 1, cur)
            cur.pop()
    yield from rec(n, n, k, [])

def min_b3(q, t, h, pa, pp):
    """exact min over integer m >= max(20,h+1) of
       m*Delta - min(pa, pp+m-1-h)*(q+Delta)"""
    Delta = 2 * q + t
    m0 = max(20, h + 1)
    mb = pa - pp + h + 1
    cands = {m0}
    for m in (mb - 1, mb, mb + 1):
        if m >= m0:
            cands.add(m)
    best = None; bestm = None
    for m in sorted(cands):
        B3 = min(pa, pp + m - 1 - h)
        val = m * Delta - B3 * (q + Delta)
        if best is None or val < best:
            best, bestm = val, m
    mtail = max(m0, mb, 1)
    assert min(pa, pp + mtail - 1 - h) == pa
    for m in range(m0, min(mtail + 20, m0 + 100) + 1):
        B3 = min(pa, pp + m - 1 - h)
        val = m * Delta - B3 * (q + Delta)
        assert val >= best, (q, t, h, pa, pp, m, val, best)
    return best, bestm

def apairs_for(t):
    out = []
    A1 = 1
    while A1 < 200:
        A2lo = 5 if A1 == 1 else 2 * A1 + 3
        if t + A1 + A2lo < 4 * (A2lo - 1):
            if A1 > 1:
                break
        A2 = A2lo
        added = False
        while t + A1 + A2 >= 4 * (A2 - 1):
            out.append((A1, A2, t + A1 + A2))
            added = True
            A2 += 1
        if A1 > 1 and not added:
            break
        A1 += 1
    return out

def scan_k2dh(t, verbose=True):
    stats = dict(t=t, Apairs=0, partitions=0, closure_failing_checked=0,
                 closure_holding_killed=0, B3_killed=0, survivors=[],
                 min_b3=None, maxpa=0)
    Aps = apairs_for(t)
    stats['Apairs'] = len(Aps)
    for (A1, A2, R) in Aps:
        for mu in partitions_having_k_ge(R, 4, A2 - 1):
            stats['partitions'] += 1
            M = mu[0] if mu else 0
            qvalid = max(41, 2 * M + 2, 2 * A2 - 1)
            qcl = max(A1 + A2 + M + 1, 2 * A1 + M + 1) + 1
            if qvalid >= qcl:
                stats['closure_holding_killed'] += 1
                continue
            for q in range(qvalid, qcl):
                if (q - A1 - A2 - 1 > M) and (q - 2 * A1 - 1 > M):
                    stats['closure_holding_killed'] += 1
                    continue
                lam = [q - A1, q - A2] + list(mu)
                h, pa, pp, zp = pair_counts(lam, q)
                stats['closure_failing_checked'] += 1
                stats['maxpa'] = max(stats['maxpa'], pa)
                mn, marg = min_b3(q, t, h, pa, pp)
                if stats['min_b3'] is None or mn < stats['min_b3']:
                    stats['min_b3'] = mn
                if mn < 0:
                    stats['survivors'].append((q, A1, A2, tuple(mu), h, pa, pp, mn, marg))
                else:
                    stats['B3_killed'] += 1
    if verbose:
        print(f"t={t}: Apairs={stats['Apairs']} partitions_|T|>=4={stats['partitions']} "
              f"closure_failing_checked={stats['closure_failing_checked']} "
              f"B3_killed={stats['B3_killed']} survivors={len(stats['survivors'])} "
              f"maxpa={stats['maxpa']} min_B3={stats['min_b3']}")
    return stats

def main():
    audit_admissibility()
    ts = [int(x) for x in sys.argv[1:]] or [27, 28, 29]
    for t in ts:
        st = scan_k2dh(t)
        for s in st['survivors'][:10]:
            print("SURVIVOR", s)

if __name__ == '__main__':
    main()

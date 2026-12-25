#!/usr/bin/env python3
"""Exact larger-box controls for the corner bound.

Enumerates every nonempty divisor-closed subset containing 0 in the boxes
[0,3]x[0,3]x[0,2] (48 monomials) and [0,4]x[0,3]x[0,2] (60 monomials).
For every shape with |X_1|=3 and corners C > floor(2*sqrt(|X|)-1),
the exact residue-injection search mod |X| proves no injection exists.
All arithmetic is exact integer arithmetic.
"""
import sys, itertools, math, time
from pathlib import Path
repo = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(repo / 'research' / 'etame-rit-n3'))
import ritlib as R

def all_divsets_box_iter(dims):
    A,B,C = dims
    mons = [t for t in itertools.product(range(A),range(B),range(C))]
    mons.sort(key=lambda t: (sum(t), t))
    idx = {t:i for i,t in enumerate(mons)}
    preds = []
    for t in mons:
        ps = []
        for j in range(3):
            if t[j] > 0:
                u = list(t); u[j] -= 1
                ps.append(idx[tuple(u)])
        preds.append(ps)
    n = len(mons); chosen = set()
    def rec(i):
        if i == n:
            yield frozenset(mons[j] for j in chosen); return
        if all(p in chosen for p in preds[i]):
            chosen.add(i); yield from rec(i+1); chosen.remove(i)
        if i != 0:
            yield from rec(i+1)
    yield from rec(0)

def main():
    t0 = time.time()
    expected = {
        (4,4,3): dict(total=24695, full=24568, high=30, maxC=10),
        (5,4,3): dict(total=116423, full=116220, high=89, maxC=11),
    }
    for dims in [(4,4,3),(5,4,3)]:
        total = full = high = high_inj = 0; maxC = 0
        for X in all_divsets_box_iter(dims):
            total += 1
            if len(X) < 4 or R.n1_of(X) != 3: continue
            full += 1
            m = len(X); C = len(R.corners_of(X))
            bd = math.isqrt(4*m) - 1
            maxC = max(maxC, C)
            if C > bd:
                high += 1
                if R.has_inj3(X, m, R.diffs_of(X)):
                    high_inj += 1
        e = expected[dims]
        assert total == e['total'], (dims, 'total', total)
        assert full == e['full'], (dims, 'full', full)
        assert high == e['high'], (dims, 'high', high)
        assert maxC == e['maxC'], (dims, 'maxC', maxC)
        assert high_inj == 0, (dims, 'high_inj', high_inj)
        print(f"box {dims}: total nonempty={total}, |X1|=3={full}, C>bound shapes={high}, none injective mod |X|; max C={maxC}")
    print("BOX CONTROLS PASSED (elapsed %.2fs)" % (time.time()-t0))

if __name__ == '__main__':
    main()

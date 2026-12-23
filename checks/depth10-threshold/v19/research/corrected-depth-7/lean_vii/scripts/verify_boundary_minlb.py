#!/usr/bin/env python3
"""Exact boundary min-LB assertion (Python int/Fraction; no float).

The native Lean CertCheck checks every stored lb equals the recomputed exact
dual value; here we assert the minimum stored boundary lb equals the pinned
exact fraction and identify its profile/cell.  Also asserts 212 records.
"""
import os, json
from fractions import Fraction as F
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
EXPECT = F(5365892975789031691226958557661270132368232453013690125300681011300570575134930468947165141594445653029420101431616993842131,
           645306506289151017877341092453213255372802614311944804210870347404078327691267944668145124179585952636639997880)

def main():
    best = None; info = None; n = 0; profiles = set()
    for line in open(os.path.join(ROOT, 'data', 'q28_boundary_fast.jsonl')):
        if not line.strip():
            continue
        r = json.loads(line); n += 1
        assert r['q'] == 28 and r['mode'] == 'cell'
        profiles.add(tuple(r['p']))
        lb = F(*r['lb'])
        if best is None or lb < best:
            best = lb
            info = (r['n'], tuple(r['p']), r['lam'], r['mu'], r['op'])
    assert n == 212 and len(profiles) == 53
    assert best == EXPECT, (best, EXPECT)
    assert info[0] == 27 and info[1] == (26, 1) + (0,) * 24
    assert (info[2], info[3], info[4]) == ('0', '1/2', 1)
    print('BOUNDARY MIN-LB PASSED: records=%d profiles=%d min_lb=%d/%d at n=27 p=(26,1,0^24) cell=(0,1/2,1)'
          % (n, len(profiles), best.numerator, best.denominator))

if __name__ == '__main__':
    main()

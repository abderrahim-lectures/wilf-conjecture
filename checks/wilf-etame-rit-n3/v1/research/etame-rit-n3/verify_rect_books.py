#!/usr/bin/env python3
"""Exact verification of rectangular book family R_{r1,r2,c} (r1,r2,c>=2).

R = {(i,0,k): 0<=i<r1, 0<=k<c} union {(0,j,k): 1<=j<r2, 0<=k<c}.
Checks size, injection phi=i-j+(r1+r2-1)k mod c(r1+r2-1), explicit matching
covering (r1+r2-2)c-2 vertices, and positive RIT margin 2c(r1+r2-3)>0.
"""
import sys, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import ritlib as R

def rect_book(r1, r2, c):
    X = set()
    for i in range(r1):
        for k in range(c):
            X.add((i, 0, k))
    for j in range(1, r2):
        for k in range(c):
            X.add((0, j, k))
    return frozenset(X)

def main():
    t0 = time.time()
    checked = 0
    for r1 in range(2, 7):
        for r2 in range(2, 7):
            for c in range(2, 6):
                X = rect_book(r1, r2, c)
                q = r1 + r2 - 1
                m = c * q
                assert len(X) == m, (r1, r2, c, len(X), m)
                assert R.n1_of(X) == 3
                D = m - 4
                assert D == len(X) - 4
                assert R.verify_map3(X, m, 1, -1, q)
                # explicit matching
                m1 = (r1 - 1, 0, c - 1)
                m2 = (0, r2 - 1, c - 1)
                used = set(); pairs = []; loops = []
                # page 1: complement to m1, all (i,0,k) except m1 and (0,0,0)
                for i in range(r1):
                    for k in range(c):
                        u = (i, 0, k)
                        if u == (0, 0, 0) or u == m1:
                            continue
                        v = (m1[0] - i, 0, m1[2] - k)
                        assert v in X and v != (0, 0, 0)
                        if u == v:
                            if u not in used and u not in loops:
                                assert (2*u[0], 0, 2*u[2]) in X
                                loops.append(u); used.add(u)
                        else:
                            a, b = (u, v) if u < v else (v, u)
                            if a not in used and b not in used:
                                assert (a[0]+b[0], a[1]+b[1], a[2]+b[2]) in X
                                pairs.append((a, b)); used.add(a); used.add(b)
                covered1 = len(used)
                assert covered1 == r1 * c - 2, (r1, c, covered1)
                # page 2: complement to m2, omitting pairs containing a nonzero axis point
                for j in range(1, r2):
                    for k in range(c):
                        u = (0, j, k)
                        v = (0, m2[1] - j, m2[2] - k)
                        if v == (0, 0, 0):
                            continue
                        if v[1] == 0 and v[2] > 0:  # omit pairs containing nonzero axis point
                            continue
                        if u == v:
                            if u not in used:
                                assert (0, 2*u[1], 2*u[2]) in X
                                loops.append(u); used.add(u)
                        else:
                            a, b = (u, v) if u < v else (v, u)
                            if a not in used and b not in used:
                                assert (0, a[1]+b[1], a[2]+b[2]) in X
                                pairs.append((a, b)); used.add(a); used.add(b)
                covered = R.verify_matching_certificate(X, pairs, loops)
                assert covered == (r1 + r2 - 2) * c - 2, (r1, r2, c, covered)
                marg_lb = 4 * covered - 2 * D
                assert marg_lb == 2 * c * (r1 + r2 - 3) > 0
                checked += 1
    print(f'rectangular books R_{{r1,r2,c}}: {checked} triples (2<=r1,r2<=6, 2<=c<=5)')
    print('  injection (1,-1,q) mod c*q verified; explicit matching covers (r1+r2-2)c-2; margin=2c(r1+r2-3)>0')
    # control: smallest rectangular book r1=r2=c=2 has m=6, margin 4
    X = rect_book(2, 2, 2)
    assert len(X) == 6 and R.n1_of(X) == 3 and len(X) - 4 == 2
    assert R.verify_map3(X, 6, 1, -1, 3)
    # separate cube positive control {0,1}^3: m8, injection (1,2,4), margin 16
    cube = frozenset((i,j,k) for i in (0,1) for j in (0,1) for k in (0,1))
    assert R.verify_map3(cube, 8, 1, 2, 4)
    assert 4 * R.vm_subset_dp(cube) - 2 * (8 - 4) == 16
    print('RECTANGULAR BOOK CHECKS PASSED (elapsed %.2fs)' % (time.time()-t0))

if __name__ == '__main__':
    main()

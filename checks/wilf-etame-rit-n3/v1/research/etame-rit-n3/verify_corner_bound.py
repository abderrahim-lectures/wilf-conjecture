#!/usr/bin/env python3
"""Exact check of intermediate statements on residue-injective 3-var downsets.

Claim (C-bound, finite verification up to m=17): every 3-variable divset X of
size m<=17 with |X1|=3 that admits an injective linear map Z^3->Z/m on X has
at most floor(2*sqrt(m)-1) maximal monomials (corners).  Sharp for the book
family (verify_book.py).  This is an intermediate conjecture, NOT proved here.

Also checks, at m=14, that the stronger claim "some coordinate axis has all
slices two-corner (<=2 corners)" is FALSE, and at m=13 that C-bound alone does
not imply RIT (the minimal wild shapes attain the bound yet have margin -2).
"""
import sys, time, math
from collections import Counter
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import ritlib as R

EXPECTED_INJ = {4:1,5:6,6:18,7:43,8:91,9:165,10:273,11:426,12:630,
                13:890,14:1269,15:1584,16:2142,17:2643}
EXPECTED_MAXCORN = {4:3,5:3,6:3,7:4,8:4,9:5,10:5,11:5,12:5,
                    13:6,14:6,15:6,16:7,17:7}

def slice_partitions(X, axis):
    slices = {}
    for u in X:
        coord = u[axis]
        rem = tuple(u[t] for t in range(3) if t != axis)
        slices.setdefault(coord, set()).add(rem)
    parts = []
    for coord in sorted(slices):
        pts = slices[coord]
        maxa = max(a for a, b in pts)
        part = []
        for a in range(maxa + 1):
            hs = [b for aa, b in pts if aa == a]
            part.append(max(hs) + 1 if hs else 0)
        while part and part[-1] == 0:
            part.pop()
        parts.append(tuple(part))
    return parts

def slice_corners(part):
    c = 0; L = len(part)
    for i, h in enumerate(part):
        if h == 0:
            continue
        nxt = part[i + 1] if i + 1 < L else 0
        if h > nxt:
            c += 1
    return c

def main():
    t0 = time.time()
    inj_count = Counter(); max_corn = {}; max_example = {}
    for seq in R.gen_3d_downsets_max_size(17):
        X = R.shape_from_seq(seq)
        m = len(X)
        if R.n1_of(X) != 3:
            continue
        if not R.has_inj3(X, m, R.diffs_of(X)):
            continue
        inj_count[m] += 1
        c = len(R.corners_of(X))
        if m not in max_corn or c > max_corn[m]:
            max_corn[m] = c; max_example[m] = seq
    assert dict(inj_count) == EXPECTED_INJ, ('injective counts', dict(inj_count))
    assert max_corn == EXPECTED_MAXCORN, ('max corners', max_corn)
    for m in range(4, 18):
        bound = math.isqrt(4 * m) - 1  # floor(2*sqrt(m)-1)
        assert max_corn[m] <= bound, (m, max_corn[m], bound)
    print('corner bound C <= floor(2*sqrt(m)-1) checked for all residue-injective')
    print('  |X1|=3 divsets with |X|<=17; injective counts and max-corner table:')
    for m in range(4, 18):
        print(f'  m={m:2d} inj={inj_count[m]:4d} maxC={max_corn[m]} bound={math.isqrt(4*m)-1}')
    # Refutation of two-corner-sliced claim at m=14
    seq14 = ((4,2,1),(3,2),(1,),(1,))
    X14 = R.shape_from_slices(seq14)
    assert len(X14) == 14 and R.n1_of(X14) == 3
    assert R.verify_map3(X14, 14, 1, 11, 9)
    assert R.has_inj3(X14, 14, R.diffs_of(X14))
    axis_info = []
    for axis in range(3):
        parts = slice_partitions(X14, axis)
        axis_info.append(max(slice_corners(p) for p in parts))
    assert axis_info == [3,3,3], axis_info
    covered, _, _ = R.vm_net_certificate(X14)
    assert 4 * covered - 2 * (14 - 4) >= 0
    print('two-corner-slice conjecture refuted at m=14: shape', seq14,
          'injective (1,11,9) mod 14; max slice corners on axes x,y,z =', axis_info)
    # Corner bound alone is insufficient: m=13 wild shapes attain bound 6
    wild13 = []
    for seq in R.gen_3d_downsets_max_size(13):
        X = R.shape_from_seq(seq)
        if len(X) != 13 or R.n1_of(X) != 3:
            continue
        V, loops, edges = R.graph_data(X)
        vm = R.vm_subset_dp(X)
        if 4 * vm - 2 * 9 < 0:
            wild13.append((len(R.corners_of(X)), 4 * vm - 18))
    assert wild13 == [(6, -2), (6, -2), (6, -2)], wild13
    assert math.isqrt(4 * 13) - 1 == 6
    print('corner bound alone does not imply RIT: 3 wild m=13 shapes all have C=6=bound and margin -2')
    print('CORNER-BOUND CHECKS PASSED (elapsed %.2fs)' % (time.time()-t0))

if __name__ == '__main__':
    main()

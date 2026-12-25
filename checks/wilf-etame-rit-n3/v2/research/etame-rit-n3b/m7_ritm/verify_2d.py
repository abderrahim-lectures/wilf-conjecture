#!/usr/bin/env python3
"""Exact finite verification of 2 vm(G(X)) >= |D(X)| = m-3 for all 2-variable
downsets of size <= 30, via three explicit matching families:

  * box matching M_w: complement u -> w-u inside the box of a corner w;
  * row-halving matching M_row: pair within row i using target row 2i;
  * column-halving matching M_col: transpose of M_row.

Every matching certificate is directly verified: disjoint endpoints, nonzero
vertices, each true edge sums into X, each loop has 2u in X.  No floating
point and no heuristic solver is used.
"""
import sys, time
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import ritm_lib as L
R = L.R

MAXM = 30


def shape2d(seq):
    X = set()
    for i, w in enumerate(seq):
        for j in range(w):
            X.add((i, j, 0))
    return frozenset(X)


def colheights(seq):
    W = seq[0]
    return tuple(sum(1 for w in seq if w > j) for j in range(W))


def verify_matching(X, pairs, loops, label):
    used = set()
    covered = 0
    for u, v in pairs:
        assert u != v and u in X and v in X and u != (0, 0, 0) and v != (0, 0, 0)
        s = (u[0] + v[0], u[1] + v[1], u[2] + v[2])
        assert s in X, (label, u, v, s)
        assert u not in used and v not in used
        used.add(u); used.add(v); covered += 2
    for u in loops:
        assert u in X and u != (0, 0, 0)
        s = (2 * u[0], 2 * u[1], 2 * u[2])
        assert s in X, (label, u, s)
        assert u not in used
        used.add(u); covered += 1
    return covered


def row_matching(seq):
    """Return (pairs, loops) for M_row."""
    h = len(seq)
    W = seq[0]
    pairs = []; loops = []
    # row 0: pairs j <-> W-1-j inside j=1..W-2
    for j in range(1, W - 1):
        k = W - 1 - j
        if j < k:
            pairs.append(((0, j, 0), (0, k, 0)))
        elif j == k:
            loops.append((0, j, 0))
    for i in range(1, (h - 1) // 2 + 1):
        w = seq[2 * i]
        for j in range(w):
            k = w - 1 - j
            if j < k:
                pairs.append(((i, j, 0), (i, k, 0)))
            elif j == k:
                loops.append((i, j, 0))
    return pairs, loops


def transpose_pairs(pairs, loops):
    tp = [((u[1], u[0], 0), (v[1], v[0], 0)) for (u, v) in pairs]
    tl = [(u[1], u[0], 0) for u in loops]
    return tp, tl


def box_matching(X):
    corners = R.corners_of(X)
    best = None
    for w in corners:
        area = (w[0] + 1) * (w[1] + 1)
        if best is None or area > best[0]:
            best = (area, w)
    area, w = best
    pairs = []; loops = []
    for i in range(w[0] + 1):
        for j in range(w[1] + 1):
            u = (i, j, 0)
            if u == (0, 0, 0) or u == w:
                continue
            v = (w[0] - i, w[1] - j, 0)
            if u < v:
                pairs.append((u, v))
            elif u == v:
                loops.append(u)
    return pairs, loops, area


def main():
    t0 = time.time()
    cnt = 0; cntD = 0; fail = 0; hist = {}
    shapes_fail_criterion = []
    def gen(seq, s):
        yield seq
        prev = seq[-1] if seq else MAXM
        for w in range(1, min(prev, MAXM - s) + 1):
            yield from gen(seq + (w,), s + w)
    for w in range(1, MAXM + 1):
        for seq in gen((w,), w):
            X = shape2d(seq)
            m = len(X)
            if R.n1_of(X) != 2:
                continue
            cnt += 1
            D = m - 3
            if D <= 0:
                continue
            cntD += 1
            p1, l1 = row_matching(seq)
            c1 = verify_matching(X, p1, l1, 'row')
            _p2, _l2 = row_matching(colheights(seq))
            p2, l2 = transpose_pairs(_p2, _l2)
            c2 = verify_matching(X, p2, l2, 'col')
            p3, l3, _ = box_matching(X)
            c3 = verify_matching(X, p3, l3, 'box')
            best = max(c1, c2, c3)
            hist[best] = hist.get(best, 0) + 1
            if 2 * best < D:
                fail += 1
                shapes_fail_criterion.append(seq)
            # individually each of c1,c2,c3 is a valid lower bound on vm
            assert 2 * best >= D, ("2vm<D", seq, m, D, best)
    assert fail == 0
    # Sharpness of the three-matching criterion: at m=32 the shape
    # X = D_2(Y), Y=(4,2,1,1), has B=R=C=14 < ceil((32-3)/2)=15, while an
    # explicit directly verified matching covers 22 vertices (>=15).
    seq = (8, 8, 4, 4, 2, 2, 2, 2)
    X = shape2d(seq)
    m = len(X); D = m - 3
    p1, l1 = row_matching(seq)
    c1 = verify_matching(X, p1, l1, 'row')
    _p2, _l2 = row_matching(colheights(seq))
    p2, l2 = transpose_pairs(_p2, _l2)
    c2 = verify_matching(X, p2, l2, 'col')
    p3, l3, _ = box_matching(X)
    c3 = verify_matching(X, p3, l3, 'box')
    assert (c1, c2, c3) == (14, 14, 14) and 2 * 14 < D
    vm_lb, pairs, loops_used = R.vm_net_certificate(X)
    assert vm_lb == 22 and 2 * vm_lb >= D
    print("2D MATCHING CHECK PASSED")
    print("  all 2-variable downsets size<=%d with |X_1|=2: %d (D>0: %d)" % (MAXM, cnt, cntD))
    print("  max(M_box,M_row,M_col) >= ceil((m-3)/2) for every shape (no exception)")
    print("  sharpness at m=32 (8,8,4,4,2,2,2,2): B=R=C=14 < 15 but verified matching covers 22")
    print("  elapsed %.2fs" % (time.time() - t0))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

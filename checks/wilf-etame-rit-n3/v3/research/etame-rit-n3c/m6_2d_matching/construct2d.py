#!/usr/bin/env python3
"""Explicit recursive matching constructor and exact verifier for
vm(G(X)) >= floor(|X|/2) - 1 for every nonempty 2D downset X.

X encoded by row widths lam = (lam_0 >= ... >= lam_{h-1} >= 1).
Points (i,j) (z-coordinate 0 omitted in this module).
"""

def colheights(lam):
    W = lam[0]
    return tuple(sum(1 for w in lam if w > j) for j in range(W))

def corners(lam):
    out = []
    for i, w in enumerate(lam):
        if i + 1 == len(lam) or lam[i + 1] < w:
            out.append((i, w - 1))
    return out

def R_count(lam):
    h = len(lam)
    R = lam[0] - 2
    for i in range(1, (h - 1) // 2 + 1):
        R += lam[2 * i]
    return R

def C_count(lam):
    return R_count(colheights(lam))

def is_dil2(lam):
    h = len(lam)
    if h % 2:
        return False
    for i in range(h // 2):
        if lam[2 * i] != lam[2 * i + 1] or lam[2 * i] % 2:
            return False
    return True

def half_part(lam):
    return tuple(lam[2 * i] // 2 for i in range(len(lam) // 2))

def transpose(lam):
    return colheights(lam)

def row_matching(lam):
    """M_row on row widths lam."""
    h = len(lam)
    pairs = []
    loops = []
    # row 0: j in 1..lam0-2 paired with lam0-1-j
    for j in range(1, lam[0] - 1):
        k = lam[0] - 1 - j
        if j < k:
            pairs.append(((0, j), (0, k)))
        elif j == k:
            loops.append((0, j))
    for i in range(1, (h - 1) // 2 + 1):
        w = lam[2 * i]
        for j in range(w):
            k = w - 1 - j
            if j < k:
                pairs.append(((i, j), (i, k)))
            elif j == k:
                loops.append((i, j))
    return pairs, loops

def col_matching(lam):
    """M_col = transpose of M_row on conjugate partition."""
    mu = transpose(lam)
    pairs, loops = row_matching(mu)
    tp = [((a[1], a[0]), (b[1], b[0])) for (a, b) in pairs]
    tl = [(a[1], a[0]) for a in loops]
    return tp, tl

def construct(lam):
    """Return (pairs, loops) matching in G(X_lam) covering >= floor(m/2)-1."""
    m = sum(lam)
    if m == 1:
        return [], []
    # |X_1| <= 1: chain
    if len(lam) == 1:
        # row along j: points (0,j), j=0..m-1; pair j and m-1-j for j=1..m-2
        pairs = []; loops = []
        for j in range(1, m - 1):
            k = m - 1 - j
            if j < k:
                pairs.append(((0, j), (0, k)))
            elif j == k:
                loops.append((0, j))
        return pairs, loops
    if lam[0] == 1:
        # column along i: points (i,0)
        pairs = []; loops = []
        for i in range(1, m - 1):
            k = m - 1 - i
            if i < k:
                pairs.append(((i, 0), (k, 0)))
            elif i == k:
                loops.append((i, 0))
        return pairs, loops
    # |X_1| = 2
    if is_dil2(lam):
        Y = half_part(lam)
        my = sum(Y)
        if my == 1:
            # X = (2,2): edge (1,0)-(0,1)
            return [((1, 0), (0, 1))], []
        # recursive matching in Y
        ypairs, yloops = construct(Y)
        pairs = []; loops = []
        # lift true edges
        for (u, v) in ypairs:
            u = (u[0], u[1]); v = (v[0], v[1])
            def P(y, a, b):
                return (2 * y[0] + a, 2 * y[1] + b)
            pairs.append((P(u, 1, 1), P(v, 0, 0)))
            pairs.append((P(u, 0, 0), P(v, 1, 1)))
            pairs.append((P(u, 1, 0), P(v, 0, 1)))
            pairs.append((P(u, 0, 1), P(v, 1, 0)))
        # lift loops
        for u in yloops:
            P = lambda a, b: (2 * u[0] + a, 2 * u[1] + b)
            pairs.append((P(1, 1), P(0, 0)))
            pairs.append((P(1, 0), P(0, 1)))
        # corner gadget at a corner c of Y (nonzero since my>=2)
        c = corners(Y)[0]
        assert c != (0, 0)
        pairs.append(((1, 0), (2 * c[0], 2 * c[1] + 1)))
        pairs.append(((0, 1), (2 * c[0] + 1, 2 * c[1])))
        pairs.append(((1, 1), (2 * c[0], 2 * c[1])))
        return pairs, loops
    # non-dilation: use M_row or M_col
    if 2 * R_count(lam) >= m - 3:
        return row_matching(lam)
    else:
        assert 2 * C_count(lam) >= m - 3, lam
        return col_matching(lam)

# ---------------- verification ----------------

def check_matching(lam, pairs, loops):
    h = len(lam)
    S = set((i, j) for i in range(h) for j in range(lam[i]))
    zero = (0, 0)
    used = set()
    cov = 0
    for (u, v) in pairs:
        assert u in S and v in S and u != zero and v != zero, (lam, 'endpoint', u, v)
        assert u != v, (lam, 'pair equal', u, v)
        s = (u[0] + v[0], u[1] + v[1])
        assert s in S, (lam, 'pair sum', u, v, s)
        assert u not in used and v not in used, (lam, 'overlap pair', u, v)
        used.add(u); used.add(v); cov += 2
    for u in loops:
        assert u in S and u != zero, (lam, 'loop endpoint', u)
        assert (2 * u[0], 2 * u[1]) in S, (lam, 'loop double', u)
        assert u not in used, (lam, 'overlap loop', u)
        used.add(u); cov += 1
    return cov

def construct_G2_matching(lam):
    """matching in G_2(X) covering >= floor(n/2)+1; returns extra edge {0,c}."""
    m = sum(lam)
    pairs, loops = construct(lam)
    if m == 1:
        # loop at 0
        return pairs, loops + [(0, 0)]
    c = corners(lam)[0]
    assert c != (0, 0)
    # add edge 0-c ; c not in used
    pairs2 = pairs + [((0, 0), c)]
    return pairs2, loops

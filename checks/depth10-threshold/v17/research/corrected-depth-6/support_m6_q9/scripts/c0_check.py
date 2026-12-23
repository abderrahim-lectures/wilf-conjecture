#!/usr/bin/env python3
"""Exact computation of c(0) = min C over alpha=0 for q=9 profile (1,2,0^6).

At alpha=0 the domain is (x,y) in [0,1]^2.  The arrangement lines include the
alpha=0 slices of all critical hyperplanes and the boundary lines
x=0,x=1,y=0,y=1, so C(0,x,y) is constant on every (x,y)-cell (2D/1D/0D) lying
in [0,1]^2.  Evaluating at the centroid of each such cell gives the exact
minimum.  All arithmetic Python int / Fraction.
"""
import os, sys, json, time
from fractions import Fraction as F
from math import gcd

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'scripts'))
import q9p2_model as M
import cad_support_exact as CAD

Q = 9
setupt, run_profile, cells_fn = CAD.make_cad(Q, F(1, 3))
S = setupt(2)
l1, l2 = S['l1'], S['l2']
baseC = 42
coef = {j: 3 * (Q - j) - Q for j in range(2, Q + 1)}
cands = [(c1, c2, c1 + c2, c1 * l1 + c2 * l2)
         for (c1, c2) in S['cand'] if c1 + c2 >= 1]


def eval_eta_xy(x, y):
    Mden = x.denominator * y.denominator // gcd(x.denominator, y.denominator)
    X = x.numerator * (Mden // x.denominator)
    Y = y.numerator * (Mden // y.denominator)
    best = {0: (0, 0)}
    for (c1, c2, r, lc) in cands:
        num = lc * Mden + c1 * X + c2 * Y
        lev = num // Mden
        if lev <= Q:
            res = (c1 * X + c2 * Y) % Mden
            cur = best.get(res)
            if cur is None or (lev, r) < cur:
                best[res] = (lev, r)
    eta = [0] * (Q + 1)
    for res, (lev, sz) in best.items():
        if res != 0 and sz >= 2 and 2 <= lev <= Q:
            eta[lev] += 1
    return eta


def main():
    t0 = time.time()
    cells = cells_fn(S)
    minC = 10**9
    arg = None
    checked = 0
    for dim, (x, y), verts in cells:
        # cells do not cross the lines x=0,1,y=0,1 (they are arrangement lines)
        if not (0 <= x <= 1 and 0 <= y <= 1):
            continue
        # also require the whole cell in [0,1]^2 (centroid check sufficient,
        # but verify closure too)
        ok = True
        for (vx, vy) in verts:
            if not (0 <= vx <= 1 and 0 <= vy <= 1):
                ok = False
                break
        if not ok:
            continue
        eta = eval_eta_xy(x, y)
        C = baseC + sum(coef[j] * eta[j] for j in range(2, Q + 1))
        checked += 1
        if C < minC:
            minC = C
            arg = (dim, str(x), str(y), eta)
    out = dict(Q=9, prof=2, cells_checked=checked, minC=minC, arg=arg,
               cells_total=len(cells))
    json.dump(out, open(os.path.join(HERE, 'work', 'c0_cert.json'), 'w'), indent=1)
    print('c(0) exact minC =', minC, 'checked', checked, '/', len(cells), 'arg', arg,
          'elapsed', round(time.time() - t0, 2))


if __name__ == '__main__':
    main()

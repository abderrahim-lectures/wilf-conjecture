#!/usr/bin/env python3
"""Exact check that the 4 coarse cells are a valid coarsening of the Farey
cell LP model of order q (for all q in a range).

For every fine Farey cell of order q and its containing coarse cell, verify
for all r in 2..q and c1 in 1-r..1:
    tmin_coarse(r,c1) <= tmin_fine(r,c1)
    tmax_coarse(r,c1) >= tmax_fine(r,c1)
and for n in {q-1,q}:
    lam_coarse*n + extra_coarse <= lam_fine*n + extra_fine.
Thus every fine-model feasible vector is coarse-model feasible with no
larger objective lower bound, so the coarse model is a valid relaxation.

Exact Python int / fractions.Fraction only.
"""
import os, sys, argparse
from fractions import Fraction as F

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.path.insert(0, os.path.join(REPO, 'research/corrected-q1112'))
sys.path.insert(0, os.path.join(REPO, 'research/corrected-general-q10/q11_q12'))
import models_Q as MQ


def floor(x):
    return x.numerator // x.denominator


def ceil(x):
    return -((-x.numerator) // x.denominator)


def tmin(r, c1, lam, mu):
    # S is additive; use S=0, only the shift matters
    return floor(c1 * lam) if c1 >= 0 else floor(c1 * mu)


def tmax_add(r, lam):
    return ceil(F(r) - F(r - 1) * lam) - 1


def extra_of(lam, op):
    return (F(1) if lam == 0 else F(1, lam.denominator)) if op else F(0)


def coarse_containing(lam, mu, op):
    if not op and lam == 0:
        return (F(0), F(0), False)
    if not op and lam == F(1, 2):
        return (F(1, 2), F(1, 2), False)
    if lam >= F(1, 2):
        # either open (1/2,1) or a closed point >1/2 or open/closed starting at1/2
        if lam == F(1, 2):
            return (F(1, 2), F(1), True)
        return (F(1, 2), F(1), True)
    # point or interval with lam < 1/2 and within [0,1/2]
    if lam == 0 and mu == 0 and not op:
        return (F(0), F(0), False)
    return (F(0), F(1, 2), True)


def check_q(q):
    fine_cells = MQ.cell_list(q)
    n_fine = 0
    for (fl, fm, fo) in fine_cells:
        cl, cm_, co = coarse_containing(fl, fm, fo)
        # verify containment of the cell in the coarse cell as intervals
        if fl == fm and not fo:
            assert cl <= fl <= cm_, (q, (fl, fm, fo), (cl, cm_, co))
            if co:
                assert cl < fl < cm_
        else:
            assert cl <= fl and fm <= cm_, (q, (fl, fm, fo), (cl, cm_, co))
            if cl == F(1, 2):
                assert fl >= F(1, 2)
            else:
                assert fm <= F(1, 2)
        for r in range(2, q + 1):
            for c1 in range(1 - r, 2):
                a = tmin(r, c1, cl, cm_)
                b = tmin(r, c1, fl, fm)
                assert a <= b, ('tmin', q, r, c1, (fl, fm, fo), (cl, cm_, co), a, b)
                a2 = tmax_add(r, cl)
                b2 = tmax_add(r, fl)
                assert a2 >= b2, ('tmax', q, r, (fl, fm, fo), (cl, cm_, co), a2, b2)
        for n in (q - 1, q):
            ec = extra_of(cl, co)
            ef = extra_of(fl, fo)
            assert cl * n + ec <= fl * n + ef, ('obj', q, n, (fl, fm, fo), (cl, cm_, co), cl * n + ec, fl * n + ef)
        n_fine += 1
    return n_fine


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--qmin', type=int, default=5)
    ap.add_argument('--qmax', type=int, default=27)
    a = ap.parse_args()
    tot = 0
    for q in range(a.qmin, a.qmax + 1):
        k = check_q(q)
        tot += k
        print('q=%d fine_cells=%d containment_ok' % (q, k))
    print('COARSE CONTAINMENT CHECK PASSED q=%d..%d total_fine_cells=%d' % (a.qmin, a.qmax, tot))


if __name__ == '__main__':
    main()

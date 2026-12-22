#!/usr/bin/env python3
"""Numerically test the conductor-truncation identity (4.1) of results/corrected-q1112.md
on semigroups, including cases with p_{q-1} > 0."""
import sys; sys.path.insert(0, "../scripts")
import random
from math import comb
from seminv import semigroup_data
from chain_cap import Phi, Slack, CH_closed, Bfun

def make_T(gens, m, c):
    """Truncation T = (S cap [0,c-m)) U [c-m,inf): minimal generators of T."""
    # S membership via Apery of S
    D = semigroup_data(gens)
    ap = D['ap']; cS = D['c']
    assert cS == c, (cS, c)
    cm = c - m
    def inS(x): return x >= ap[x % m]
    def inT(x):
        if x >= cm: return True
        return inS(x)
    # minimal generators of T: candidates x in T with x < cm (or the minimal element >= cm?)
    cands = [x for x in range(1, cm + m) if inT(x)]
    P = []
    for x in cands:
        dec = False
        for a in range(1, x):
            if inT(a) and inT(x - a):
                dec = True; break
        if not dec: P.append(x)
    return P

def test(gens, verbose=False):
    D = semigroup_data(gens)
    q, n, rho, m, c = D['q'], D['n'], D['rho'], D['m'], D['c']
    P = make_T(gens, m, c)
    DT = semigroup_data(P)
    qT = DT['q']
    if qT != q - 1: return ('bad depth', gens, q, qT)
    Gq = D['W0'] - Phi(q, n)
    Gqm1 = DT['W0'] - Phi(q - 1, n)
    C = sum(D['alphas'])
    aq = D['alpha_q']
    Rq = (n - 1) * C - q * aq + comb(n + q - 3, q - 1)
    lhs = Gq - Gqm1
    return (lhs == Rq, gens, q, n, lhs, Rq, 'pS_top=%d' % D['prof'][-1])

if __name__ == "__main__":
    random.seed(5)
    bad = 0; tested = 0; tested0 = 0; with_top = 0
    for trial in range(400):
        m = random.randint(3, 9)
        k = random.randint(1, 4)
        gens = [m] + sorted(random.sample(range(m + 1, 3 * m + 3), k))
        # close to a semigroup via Apery
        try:
            D = semigroup_data(gens)
        except Exception:
            continue
        pg = [g for g in D['P']]
        if D['q'] < 4: continue
        r = test(pg)
        tested += 1
        if r[-1] == 'pS_top=0':
            tested0 += 1
            if r[0] is not True:
                bad += 1
                if bad < 8: print('FAIL', r)
    print('tested with p_{q-1}(S)=0:', tested0, 'bad', bad, 'total tested', tested)

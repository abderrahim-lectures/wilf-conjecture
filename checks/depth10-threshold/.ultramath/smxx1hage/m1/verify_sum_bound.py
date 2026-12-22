"""Exact verification of the top-level released-primitive sum bound.

For S of depth q>=4 and top primitives x in P(S) cap I_{q-1}, let
delta_x = p_q(S \\ {x}) - p_q(S).  The released sets
Y_x = {y in I_q : y primitive in S\\{x}, decomposable in S}
are pairwise disjoint subsets of D cap I_q, hence
    sum_{x in P cap I_{q-1}} delta_x <= d_q = m - p_q.
This script checks equality and bounds in the Kunz boxes m<=8,Q<=6 and
m<=9,Q<=5, and on known witnesses.
"""
import itertools
from fractions import Fraction
from invariants import semigroup_from_apery, kunz_apery, semigroup_data


def sum_delta(d):
    m, q, c = d['m'], d['q'], d['c']
    tot = 0
    sets = []
    for w in d['P']:
        if c - m <= w < c:
            Xp = list(d['X'])
            r = w % m
            Xp[r] = w + m
            dm = semigroup_from_apery(Xp)
            delta = dm['p_q'] - d['p_q']
            assert delta >= 0
            tot += delta
            Pq_d = set(y for y in d['P'] if c <= y < c + m)
            Pq_dm = set(y for y in dm['P'] if c <= y < c + m)
            rel = Pq_dm - Pq_d
            assert len(rel) == delta
            sets.append(rel)
    allrel = set()
    for rel in sets:
        assert not (allrel & rel)
        allrel |= rel
    return tot, len(allrel)


def run_box(mmax, Qmax):
    n_sem = 0
    eq = 0
    max_ratio = (0, None)
    for m in range(3, mmax + 1):
        for xs in itertools.product(range(1, Qmax + 1), repeat=m - 1):
            X = kunz_apery(m, xs)
            if X is None:
                continue
            d = semigroup_from_apery(X)
            if d['q'] < 4:
                continue
            n_sem += 1
            tot, rel = sum_delta(d)
            assert tot == rel <= d['dq']
            if tot == d['dq']:
                eq += 1
            if d['dq'] and Fraction(tot, d['dq']) > max_ratio[0]:
                max_ratio = (Fraction(tot, d['dq']), (d['q'], m, d['c'], tot, d['dq'], tuple(d['p'])))
    print('box m<=%d Q<=%d: semigroups=%d, equality sum=d_q: %d, max ratio %s' % (
        mmax, Qmax, n_sem, eq, max_ratio))


if __name__ == '__main__':
    run_box(8, 6)
    run_box(9, 5)
    # Region-B K=9 base (m=2620) has no top primitives; check the q=7 witness
    S = semigroup_data([14, 36, 37] + list(range(98, 112)))
    assert sum_delta(S)[0] == 0  # p_{q-1}=0
    print('TOP-LEVEL RELEASED-PRIMITIVE SUM BOUND CHECKS PASSED')

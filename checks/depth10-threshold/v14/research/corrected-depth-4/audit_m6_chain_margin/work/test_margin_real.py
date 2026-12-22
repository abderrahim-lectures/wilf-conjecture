#!/usr/bin/env python3
"""Validate the margin-propagation identity on real semigroups:
  W0(S_q) - B_q(n) = [W0(S_{J'+1}) - B_{J'+1}(n)] + sum_{i=J'+2}^{q} [Slack_i(n) - F_i(n;lam_i)]
and hence  W0(S_q) - B_q(n) >= sum_{i=J'+2}^{q} [Slack_i(n) - CH(i,n,J')]  when depth J'+1 is proved.
"""
import sys, random
sys.path.insert(0, '../scripts')
from fractions import Fraction as F
from math import comb
from seminv import semigroup_data
from chain_cap import CH_closed, Slack, Bfun, Phi
from test_chain_real import band_array, Fval
from test41 import make_T

def check(gens):
    D = semigroup_data(gens)
    q, n, prof = D['q'], D['n'], D['prof']
    if q < 5 or n < 3 or prof[-1] != 0: return None
    Jp = max(j for j in range(1, q) if prof[j - 1] > 0)
    if Jp < 2 or Jp > q - 2: return None
    # truncation chain
    chain = [D]
    cur = D
    for i in range(q, Jp + 1, -1):
        P = make_T(cur['P'], cur['m'], cur['c'])
        cur = semigroup_data(P)
        assert cur['q'] == i - 1, (i, cur['q'])
        assert cur['n'] == n
        chain.append(cur)
    chain = chain[::-1]            # depth Jp+1, ..., q
    assert chain[0]['q'] == Jp + 1 and chain[-1]['q'] == q
    # telescoping identity
    lhs = chain[-1]['W0'] - Bfun(q, n)
    rhs = chain[0]['W0'] - Bfun(Jp + 1, n)
    marg = F(0)
    for S in chain[1:]:
        i = S['q']
        qi, ni, beta, lam = band_array(S)
        assert qi == i and ni == n
        Fi = Fval(i, n, lam)
        rhs += F(Slack(i, n)) - Fi
        marg += F(Slack(i, n)) - CH_closed(i, n, Jp)
    return (lhs == rhs, lhs >= marg, marg, F(lhs), gens, q, n, Jp)

random.seed(23)
tests = 0; ident_bad = 0; bound_bad = 0; pos_marg = 0
for trial in range(400):
    m = random.randint(4, 11)
    k = random.randint(1, 4)
    gens = [m] + sorted(random.sample(range(m + 1, 4 * m + 2), k))
    from math import gcd
    from functools import reduce
    if reduce(gcd, gens) != 1: continue
    try:
        r = check(gens)
    except AssertionError as e:
        print('ASSERT', gens, e); continue
    if r is None: continue
    okid, okb, marg, lhs, gens, q, n, Jp = r
    tests += 1
    if not okid:
        ident_bad += 1
        if ident_bad < 4: print('IDENTITY FAIL', gens, q, n, Jp, lhs, marg)
    if not okb:
        bound_bad += 1
        if bound_bad < 4: print('BOUND FAIL', gens, q, n, Jp, lhs, marg)
    if marg > 0: pos_marg += 1
print('tests', tests, 'identity failures', ident_bad, 'margin-bound failures', bound_bad,
      'cases with positive propagated margin', pos_marg)

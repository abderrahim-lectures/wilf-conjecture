#!/usr/bin/env python3
"""Exact checks for proof.md: shifted formula, transfer, and W obstruction."""
import argparse
import math
import random
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
sys.path.insert(0, str(REPO / 'results/verification'))
sys.path.insert(0, str(REPO / 'research/recursion-depth/m4'))
import semilib as sl
from analyze_elim import sample, elimination_data


def C(n, r):
    return math.comb(n, r) if n >= r >= 0 else 0


def phi_original(q, n):
    return (n*(n-1)*(q-1)
            + sum((n*(q-r-1)-q)*C(n+r-2, r) for r in range(2, q-1))
            - q*C(n+q-3, q-1))


def F(q, n):
    return C(n, 3) + sum(C(n+r-2, r) for r in range(4, q))


def symbolic_checks():
    import sympy as sp
    n = sp.symbols('n', integer=True, positive=True)
    k, s, b = sp.symbols('k s b', integer=True)
    phi6 = -sp.expand_func(sp.binomial(n, 3)
                          + sum(sp.binomial(n+r-2, r) for r in range(4, 6)))
    expected6 = -n*(n-1)*(n**3+11*n**2+46*n-24)/120
    assert sp.simplify(phi6-expected6) == 0
    phi5 = -sp.expand_func(sp.binomial(n, 3)+sp.binomial(n+2, 4))
    expected5 = -sp.binomial(n, 4)-n*(n-1)**2/2
    assert sp.simplify(phi5-expected5) == 0
    assert sp.simplify((-sp.binomial(n, 3)) + n*(n-1)*(n-2)/6) == 0
    Q = 3*k**2+3*k*s-12*k+s**2-6*s+11
    assert sp.expand(Q-((s-1)*(s+1)+3*(k-2)*(k+s-2))) == 0
    assert sp.expand(Q.subs(k, 1)-(s-1)*(s-2)) == 0
    product_difference = ((k+s)*(k+s-1)*(k+s-2)-k*(k-1)*(k-2))
    six_margin = (6*s*(1+s-b)+product_difference-3*s*(3*s+1))
    assert sp.expand(six_margin-(6*s*(k-1-b)+s*Q)) == 0
    print('symbolic identities: PASS')


def formula_checks(qmax=16, nmax=40):
    count = 0
    for q in range(4, qmax+1):
        for n in range(1, nmax+1):
            assert F(q, n) == -phi_original(q, n), (q, n)
            if q >= 5:
                assert F(q, n)-F(q-1, n) == C(n+q-3, q-1)
            count += 1
    for q in range(4, 16):
        for k in range(1, 20):
            for s in range(1, 15):
                n = k+s
                coarse_cubic = sum(C(k+i, 2) for i in range(s))
                assert C(n, 3)-C(k, 3) == coarse_cubic
                assert F(q, n)-F(q, k) >= coarse_cubic
                assert 2*coarse_cubic >= 2*s*k+s*(s-1)-2*s
                assert 2*(s*(s+2-k)+coarse_cubic) >= s*(3*s+1)
                count += 1
    print(f'exact formula/transfer tuples: PASS ({count} tuples; '
          f'q<=16, n<=40 plus k<20,s<15)')


def direct_invariants(A, c):
    """A separate elementary implementation for the two displayed witnesses."""
    m = min(A)
    cap = c+m
    reachable = [False]*cap
    reachable[0] = True
    for x in range(cap):
        if reachable[x]:
            for a in A:
                if x+a < cap:
                    reachable[x+a] = True
    S = set(range(c, cap)) | {x for x in range(c) if reachable[x]}
    assert c-1 not in S
    q = (c+m-1)//m
    rho = q*m-c
    P = set()
    for x in range(m, cap):
        if x not in S:
            continue
        if not any(a < x and x-a in S for a in S if a >= m):
            P.add(x)
    L = {x for x in S if x < c}
    Iq = {x for x in S if q*m-rho <= x < (q+1)*m-rho}
    Dq = Iq-P
    n = len(P & L)
    pq = len(P & Iq)
    profile = tuple(len({x for x in P if j*m-rho <= x < (j+1)*m-rho})
                    for j in range(1, q))
    W0 = n*len(L)-q*len(Dq)+rho
    W = len(P)*len(L)-c
    assert n+pq == len(P)
    assert W == W0+pq*(len(L)-q)
    return dict(profile=profile, ell=len(L), primitive_n=n, pq=pq,
                dq=len(Dq), W0=W0, W=W, P=P, S=S)


def witness_checks():
    z = direct_invariants([20, 24, 32, 91, 95, 97, 98, 105], 111)
    u = direct_invariants([20, 24, 32], 111)
    assert (z['profile'], z['ell'], z['primitive_n'], z['pq'], z['dq'],
            z['W0'], z['W']) == ((2, 1, 0, 0, 5), 27, 8, 3, 17, 123, 186)
    assert (u['profile'], u['ell'], u['primitive_n'], u['pq'], u['dq'],
            u['W0'], u['W']) == ((2, 1, 0, 0, 0), 22, 3, 15, 5, 45, 285)
    assert z['W']-u['W'] == -99
    assert set(u['S']) <= set(z['S'])
    # Cross-check against the independent project library.
    z2 = sl.invariants([20, 24, 32, 91, 95, 97, 98, 105], 111)
    u2 = sl.invariants([20, 24, 32], 111)
    for a, b in ((z, z2), (u, u2)):
        assert a['profile'] == b['profile'] and a['ell'] == b['n']
        assert a['primitive_n'] == b['PcapL'] and a['pq'] == b['pq']
        assert a['dq'] == b['dq'] and a['W0'] == b['W0'] and a['W'] == b['W']
    print('depth-6 full-W obstruction: PASS (W: 285 -> 186, difference -99)')


def random_checks(attempts, seed=6142026, maxm=45, qmax=12):
    rng = random.Random(seed)
    valid = 0
    best = None
    per_q = {q: 0 for q in range(4, qmax+1)}
    min_by_q = {}
    densities = [.005, .01, .02, .04, .08, .15, .3, .55]
    for _ in range(attempts):
        q = rng.randint(4, qmax)
        m = rng.randint(4, maxm)
        rho = rng.randrange(m)
        ps = [rng.choice(densities) for _ in range(q-1)]
        ps[-1] = rng.choice([.04, .08, .15, .3, .55])
        z = sample(m, rho, q, ps, rng)
        if z is None or not z['profile'][-1]:
            continue
        d = elimination_data(z)
        s, k, b = d['s'], d['k'], z['profile'][1]
        Delta = d['delta']
        assert Delta >= s*(1+s-b)
        assert k >= b+1
        R = Delta+F(q, k+s)-F(q, k)
        assert 2*R >= s*(3*s+1)
        assert R >= 2
        valid += 1
        per_q[q] += 1
        if q not in min_by_q or R < min_by_q[q]:
            min_by_q[q] = R
        if best is None or R < best[0]:
            best = (R, dict(A=z['A'], c=z['c'], q=q, profile=z['profile'],
                            Delta=Delta, s=s, k=k, certified_lower=s*(3*s+1)//2))
    print(f'random deletion checks: PASS ({valid} valid eliminations from '
          f'{attempts} attempts; 4<=q<={qmax}, 4<=m<={maxm}, seed={seed})')
    print('valid eliminations by q:', per_q)
    print('minimum actual Phi-transfer remainder by q:', min_by_q)
    print('global minimum record:', best)


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--symbolic', action='store_true')
    ap.add_argument('--random', type=int, default=0, metavar='ATTEMPTS')
    ap.add_argument('--seed', type=int, default=6142026)
    ap.add_argument('--maxm', type=int, default=45)
    ap.add_argument('--qmax', type=int, default=12)
    args = ap.parse_args()
    if args.symbolic:
        symbolic_checks()
    formula_checks()
    witness_checks()
    if args.random:
        random_checks(args.random, args.seed, args.maxm, args.qmax)

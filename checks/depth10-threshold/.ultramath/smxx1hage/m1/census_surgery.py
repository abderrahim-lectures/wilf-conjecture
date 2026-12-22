"""Exhaustive exact census of top-strip surgery edges for small Kunz boxes.

Enumerates all Kunz vectors x_1..x_{m-1} in [1,Q]^{m-1} satisfying the
Kunz inequalities, keeps depth q>=4, and checks the exact top-strip edge
identities on every add/remove edge.  Exact integer arithmetic only.
"""
import itertools
import sys
from collections import Counter
from invariants import semigroup_from_apery, kunz_apery


def check_add(d, r):
    m, c, q, rho, L, n = d['m'], d['c'], d['q'], d['rho'], d['L'], d['n']
    w = d['X'][r]
    assert c <= w < c + m
    x = w - m
    if x == c - 1:
        return None
    Xp = list(d['X'])
    Xp[r] = x
    dp = semigroup_from_apery(Xp)
    assert dp['m'] == m and dp['c'] == c and dp['q'] == q and dp['rho'] == rho
    assert dp['L'] == L + 1 and dp['n'] == n + 1
    assert dp['p'][q - 1] == d['p'][q - 1] + 1
    assert all(dp['p'][j] == d['p'][j] for j in range(1, q - 1))
    assert dp['alpha'][q - 1] == d['alpha'][q - 1] + 1
    delta = d['p_q'] - dp['p_q']
    assert delta >= 0
    assert dp['alpha'][q] == d['alpha'][q] - 1 + delta
    assert all(dp['alpha'][j] == d['alpha'][j] for j in range(0, q - 1))
    assert dp['dq'] == d['dq'] + delta
    assert dp['e'] == d['e'] + 1 - delta
    assert dp['W0'] == d['W0'] + L + n + 1 - q * delta
    assert dp['W'] == d['W'] + L + d['e'] + 1 - delta * (L + 1)
    # delta = swallowed top primitives y = x + s, s in S cap [m,2m)
    small = [s for s in range(m, 2 * m) if s >= d['X'][s % m]]
    Pq = set(y for y in d['P'] if c <= y < c + m)
    assert len(Pq.intersection({x + s for s in small})) == delta
    return delta


def check_rem(d, w):
    m, c, q, rho, L, n = d['m'], d['c'], d['q'], d['rho'], d['L'], d['n']
    r = w % m
    assert d['X'][r] == w and c - m <= w < c
    Xp = list(d['X'])
    Xp[r] = w + m
    dm = semigroup_from_apery(Xp)
    assert dm['m'] == m and dm['c'] == c and dm['q'] == q and dm['rho'] == rho
    assert dm['L'] == L - 1 and dm['n'] == n - 1
    assert dm['p'][q - 1] == d['p'][q - 1] - 1
    assert all(dm['p'][j] == d['p'][j] for j in range(1, q - 1))
    assert dm['alpha'][q - 1] == d['alpha'][q - 1] - 1
    delta = dm['p_q'] - d['p_q']
    assert delta >= 0
    assert dm['alpha'][q] == d['alpha'][q] + 1 - delta
    assert all(dm['alpha'][j] == d['alpha'][j] for j in range(0, q - 1))
    assert dm['dq'] == d['dq'] - delta
    assert dm['e'] == d['e'] - 1 + delta
    assert dm['W0'] == d['W0'] - (n + L - 1) + q * delta
    assert dm['W'] == d['W'] - d['e'] - L + 1 + delta * (L - 1)
    return delta


def census(mmax, Qmax):
    total = 0
    add_edges = 0
    rem_edges = 0
    add_hist = Counter()
    rem_hist = Counter()
    neg_add = []
    neg_rem = []
    w0neg = 0
    minW0 = None
    for m in range(3, mmax + 1):
        for xs in itertools.product(range(1, Qmax + 1), repeat=m - 1):
            X = kunz_apery(m, xs)
            if X is None:
                continue
            d = semigroup_from_apery(X)
            if d['q'] < 4:
                continue
            total += 1
            if d['W0'] < 0:
                w0neg += 1
            if minW0 is None or d['W0'] < minW0:
                minW0 = d['W0']
            c, q = d['c'], d['q']
            for r in range(1, m):
                w = d['X'][r]
                if c <= w < c + m and w - m != c - 1:
                    delta = check_add(d, r)
                    marg = d['L'] + d['n'] + 1 - q * delta
                    add_edges += 1
                    add_hist[marg] += 1
                    if marg < 0:
                        neg_add.append((marg, q, m, c, d['L'], d['n'], delta, tuple(d['p'])))
            for w in d['P']:
                if c - m <= w < c:
                    delta = check_rem(d, w)
                    marg = d['n'] + d['L'] - 1 - q * delta
                    rem_edges += 1
                    rem_hist[marg] += 1
                    if marg < 0:
                        neg_rem.append((marg, q, m, c, d['L'], d['n'], delta, tuple(d['p'])))
    return {
        'mmax': mmax, 'Qmax': Qmax, 'semigroups': total,
        'add_edges': add_edges, 'rem_edges': rem_edges,
        'w0neg': w0neg, 'minW0': minW0,
        'min_add': min(add_hist) if add_hist else None,
        'min_rem': min(rem_hist) if rem_hist else None,
        'neg_add': neg_add, 'neg_rem': neg_rem,
        'add_hist': dict(sorted(add_hist.items())),
        'rem_hist': dict(sorted(rem_hist.items())),
    }


if __name__ == '__main__':
    mmax = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    Qmax = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    R = census(mmax, Qmax)
    print('EXACT TOP-STRIP SURGERY CENSUS  m<=%d, Q<=%d' % (mmax, Qmax))
    print('semigroups q>=4:', R['semigroups'])
    print('add edges:', R['add_edges'], 'rem edges:', R['rem_edges'])
    print('W0<0 semigroups:', R['w0neg'], 'min W0:', R['minW0'])
    print('min add margin:', R['min_add'], 'min rem margin:', R['min_rem'])
    print('negative add cases:', len(R['neg_add']))
    for t in R['neg_add'][:20]:
        print('  ADD', t)
    print('negative rem cases:', len(R['neg_rem']))
    for t in R['neg_rem'][:20]:
        print('  REM', t)
    print('add histogram:', R['add_hist'])
    print('rem histogram:', R['rem_hist'])

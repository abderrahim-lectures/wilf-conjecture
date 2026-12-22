"""Exact verification of the top-strip surgery calculus."""
import random
from invariants import semigroup_data, top_strip_gaps, add_top_gap, top_primitives, remove_top_primitive


def check_semigroup(d):
    S = d
    c, m, q, rho = S['c'], S['m'], S['q'], S['rho']
    assert S['L'] == sum((q - i) * S['alpha'][i] for i in range(q))
    assert S['dq'] == m - S['p_q']
    assert S['W0'] == S['n'] * S['L'] - q * S['dq'] + rho
    assert S['W'] == S['e'] * S['L'] - c
    assert S['e'] == S['n'] + S['p_q']
    assert S['rho'] == q * m - c and 0 <= S['rho'] < m


def test_one(d, verbose=False):
    check_semigroup(d)
    assert d['q'] >= 4
    c, m, q = d['c'], d['m'], d['q']
    # Top-strip additions x < c-1
    for x in top_strip_gaps(d):
        if x == c - 1:
            continue
        dp = add_top_gap(d, x)
        check_semigroup(dp)
        assert dp['m'] == m and dp['c'] == c and dp['q'] == q and dp['rho'] == d['rho']
        # delta = number of top primitives swallowed
        small = [s for s in range(m, 2 * m) if s >= d['X'][s % m]]
        Pq = set(w for w in d['P'] if c <= w < c + m)
        hit = Pq.intersection(set(x + s for s in small))
        delta = len(hit)
        assert dp['L'] == d['L'] + 1
        assert dp['n'] == d['n'] + 1
        assert dp['e'] == d['e'] + 1 - delta
        assert dp['dq'] == d['dq'] + delta
        assert dp['p'][q - 1] == d['p'][q - 1] + 1
        for j in range(1, q - 1):
            assert dp['p'][j] == d['p'][j]
        assert dp['alpha'][q - 1] == d['alpha'][q - 1] + 1
        assert dp['alpha'][q] == d['alpha'][q] - 1 + delta
        for j in range(0, q - 1):
            assert dp['alpha'][j] == d['alpha'][j]
        assert dp['p_q'] == d['p_q'] - delta
        assert d['p_q'] - dp['p_q'] == delta, (d, x, delta, dp['p_q'], d['p_q'])
        assert dp['W0'] == d['W0'] + d['L'] + d['n'] + 1 - q * delta
        assert dp['W'] == d['W'] + d['L'] + d['e'] + 1 - delta * (d['L'] + 1)
    # Top-strip primitive removals
    for x in top_primitives(d):
        dm = remove_top_primitive(d, x)
        check_semigroup(dm)
        assert dm['m'] == m and dm['c'] == c and dm['q'] == q and dm['rho'] == d['rho']
        assert dm['L'] == d['L'] - 1
        assert dm['n'] == d['n'] - 1
        assert dm['p'][q - 1] == d['p'][q - 1] - 1
        for j in range(1, q - 1):
            assert dm['p'][j] == d['p'][j]
        delta = dm['p_q'] - d['p_q']
        assert delta >= 0
        # released top primitives: primitive in dm (=S\{x}), decomposable in S
        Pq_dm = set(w for w in dm['P'] if c <= w < c + m)
        Pq_d = set(w for w in d['P'] if c <= w < c + m)
        released = Pq_dm - Pq_d
        assert len(released) == delta
        assert all((y - x) >= 0 and (y - x) >= dm['X'][(y - x) % m] for y in released)
        assert dm['e'] == d['e'] - 1 + delta
        assert dm['dq'] == d['dq'] - delta
        assert dm['alpha'][q - 1] == d['alpha'][q - 1] - 1
        assert dm['alpha'][q] == d['alpha'][q] + 1 - delta
        for j in range(0, q - 1):
            assert dm['alpha'][j] == d['alpha'][j]
        assert dm['W0'] == d['W0'] - (d['n'] + d['L'] - 1) + q * delta
        assert dm['W'] == d['W'] - d['e'] - d['L'] + 1 + delta * (d['L'] - 1)
        if verbose:
            print('remove', x, 'delta', delta, 'W0', d['W0'], '->', dm['W0'])


def random_gens(rng):
    from math import gcd
    while True:
        m = rng.randint(3, 16)
        k = rng.randint(1, 5)
        extra = rng.sample(range(m + 1, 5 * m + 3), k)
        g = m
        for x in extra:
            g = gcd(g, x)
        if g == 1:
            return [m] + extra


if __name__ == '__main__':
    rng = random.Random(20261221)
    tested = 0
    for _ in range(150):
        gens = random_gens(rng)
        d = semigroup_data(gens)
        if d['q'] < 4:
            continue
        test_one(d)
        tested += 1
    # known witnesses
    W7 = semigroup_data([14, 36, 37] + list(range(98, 112)))
    test_one(W7, verbose=True)
    B4 = semigroup_data([572] + [572 + x for x in (286, 287, 290, 299, 318, 357, 429)] + list(range(4 * 572, 5 * 572)))
    test_one(B4, verbose=True)
    print('TOP-STRIP SURGERY CHECKS PASSED on', tested, 'random semigroups + 2 witnesses')

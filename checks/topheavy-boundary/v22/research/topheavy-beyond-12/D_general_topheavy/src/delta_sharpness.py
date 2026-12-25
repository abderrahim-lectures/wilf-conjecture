#!/usr/bin/env python3
"""Exact combinatorial certificate for the top-heavy delta bound
delta >= floor(q/2)-1 and its sharpness witnesses.

DP over multisets of primitive levels l_t in [1,q-1] with |q-sum l_t| <= r-1
(the Lemma 2.1 level constraint for a decomposable Apéry element in I_q).
Cost of a level multiset is sum of (q-1-j) over used distinct levels j<=q-2,
which lower-bounds delta = sum_{j=1}^{q-2} (q-1-j) alpha_j.
Exact Python integers only.
"""
import os, sys, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import core

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WORK = os.path.join(HERE, 'work')


def min_cost(q):
    INF = 10**12
    Rmax = q
    Smax = (q - 1) * q
    dp = {(0, 0): (0, ())}
    for j in range(1, q):
        w = (q - 1 - j) if j <= q - 2 else 0
        ndp = {}
        for (r, S), (c, path) in dp.items():
            key = (r, S)
            if key not in ndp or c < ndp[key][0]:
                ndp[key] = (c, path)
            for n in range(1, Rmax - r + 1):
                nr = r + n; nS = S + j * n
                if nS > Smax:
                    break
                nc = c + w
                key = (nr, nS)
                if key not in ndp or nc < ndp[key][0]:
                    ndp[key] = (nc, path + ((j, n),))
        dp = ndp
    best = INF; arg = None
    for (r, S), (c, path) in dp.items():
        if r >= 2 and abs(q - S) <= r - 1 and c < best:
            best = c; arg = (r, S, path)
    return best, arg


def main():
    out = {'dp': {}, 'sharp_semigroup_witnesses': {}}
    for q in range(4, 31):
        cost, arg = min_cost(q)
        assert cost == q // 2 - 1, (q, cost)
        r, S, path = arg
        assert r >= 2 and abs(q - S) <= r - 1
        out['dp'][str(q)] = dict(min_cost=cost, bound=q // 2 - 1,
                                 r=r, S=S, levels=[list(x) for x in path])
    # attach smallest realizable equality witnesses from controls summary (q=4..8)
    summ = json.load(open(os.path.join(WORK, 'controls_summary.json')))
    for qs, rec in summ['min_delta_by_q'].items():
        q = int(qs)
        if 4 <= q <= 8:
            assert rec['delta'] == q // 2 - 1
            out['sharp_semigroup_witnesses'][qs] = rec['v']
    with open(os.path.join(WORK, 'delta_sharpness.json'), 'w') as f:
        json.dump(out, f, indent=1, sort_keys=True)
    print('DELTA SHARPNESS PASS q=4..30:', {q: out['dp'][str(q)]['min_cost'] for q in range(4, 31)})
    print('  sharp semigroup witnesses q=4..8:', {q: out['sharp_semigroup_witnesses'][str(q)]['m'] for q in range(4, 9)})


if __name__ == '__main__':
    main()

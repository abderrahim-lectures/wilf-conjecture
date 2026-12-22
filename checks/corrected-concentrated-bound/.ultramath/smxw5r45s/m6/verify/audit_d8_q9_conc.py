#!/usr/bin/env python3
"""Independent exact verification of d8's q=9 concentrated strong-gap trees.

Reconstructs the relaxation from definitions (T_r caps, condensed Macaulay,
SC-h scaling, binary-support z with big-M (C)) in the generator's row order
and checks every leaf dual with fractions.Fraction.
"""
from fractions import Fraction as F
from math import comb
import json, os


def B(n, r):
    return comb(n + r - 2, r)


def K(q, n):
    return n * (n - 1) * (q - 1) + comb(n + q - 2, q - 1) - n * n


def build(q, n):
    vs = [(j, r) for r in range(2, q + 1) for j in range(r, min(q, 2 * r - 1) + 1)]
    idx = {v: i for i, v in enumerate(vs)}
    N = len(vs)
    TOT = 2 * N
    c = [F(0)] * TOT
    for i, (j, r) in enumerate(vs):
        c[i] = F(n * (q - j) - q)
    rows = []

    def add(d, u):
        dd = {k: F(v) for k, v in d.items() if v != 0}
        if dd:
            rows.append((dd, F(u)))
    for r in range(2, q + 1):
        add({idx[(j, r)]: 1 for j in range(r, min(q, 2 * r - 1) + 1)}, B(n, r))
    for r in range(2, q + 1):
        for w in range(1, q - r + 2):
            d = {}
            for j in range(r, min(q, r + w - 1) + 1):
                if (j, r) in idx:
                    d[idx[(j, r)]] = d.get(idx[(j, r)], 0) + r
            if r == 2:
                if d:
                    add(d, (n - 1 + 1) * (n - 1))
            else:
                for j in range(r - 1, min(q, r - 1 + w - 1) + 1):
                    if (j, r - 1) in idx:
                        d[idx[(j, r - 1)]] = d.get(idx[(j, r - 1)], 0) - (n + r - 2)
                if d:
                    add(d, 0)
    for r in range(2, q + 1):
        for u in range(r, min(q, 2 * r - 1) + 1):
            if (u, r) not in idx:
                continue
            for k in range(1, q // r + 1):
                for h in range(0, q - k * r + 1):
                    if k * u + h - k + 1 > q:
                        s = k * r + h
                        d = {idx[(u, r)]: 1}
                        for j in range(s, min(q, 2 * s - 1) + 1):
                            if (j, s) in idx:
                                d[idx[(j, s)]] = d.get(idx[(j, s)], 0) + 1
                        add(d, B(n, s))
    for i, (u, r) in enumerate(vs):
        add({i: 1, N + i: -B(n, r)}, 0)
    for i in range(N):
        add({N + i: 1}, 1)
    b = n - 1
    strata = [(1, 1, None, b)] + [(u, r, (u, r), None) for (u, r) in vs]
    M = sum(B(n, r) for r in range(2, q + 1)) + b + 10
    for ia, (u, r, keya, fixa) in enumerate(strata):
        for ib in range(ia, len(strata)):
            v, s, keyb, fixb = strata[ib]
            t = r + s
            if t > q:
                continue
            Kmax = min(q, u + v - 2)
            d = {}
            nz = 0
            if r >= 2:
                d[idx[(u, r)]] = d.get(idx[(u, r)], 0) + 1
                d[N + idx[(u, r)]] = d.get(N + idx[(u, r)], 0) + M
                nz += 1
            if s >= 2:
                d[idx[(v, s)]] = d.get(idx[(v, s)], 0) + 1
                d[N + idx[(v, s)]] = d.get(N + idx[(v, s)], 0) + M
                nz += 1
            for l in range(t, Kmax + 1):
                if (l, t) in idx:
                    d[idx[(l, t)]] = d.get(idx[(l, t)], 0) + 1
            cb = (fixa if r == 1 else 0) + (fixb if s == 1 else 0)
            add(d, B(n, t) + 1 - cb + nz * M)
    return dict(vs=vs, idx=idx, N=N, TOT=TOT, c=c, rows=rows, const=F(K(q, n)), q=q, n=n)


def check_dual(model, fixed, ypairs):
    N0, TOT = model['N'], model['TOT']
    fixed_cols = {N0 + z: F(v) for z, v in fixed.items()}
    acc = [F(0)] * TOT
    dualobj = F(0)
    y = {}
    for ri, num, den in ypairs:
        assert 0 <= ri < len(model['rows'])
        y[ri] = y.get(ri, F(0)) + F(num, den)
    for ri, yy in y.items():
        assert yy <= 0, ('dual sign', ri, yy)
        d, ub = model['rows'][ri]
        rhs = ub
        for k, v in d.items():
            if k in fixed_cols:
                rhs -= v * fixed_cols[k]
            else:
                acc[k] += v * yy
        dualobj += yy * rhs
    for j in range(TOT):
        if j in fixed_cols:
            continue
        assert acc[j] <= model['c'][j], ('dual infeasible', j, acc[j], model['c'][j])
    return model['const'] + dualobj + sum(model['c'][j] * v for j, v in fixed_cols.items())


def verify_tree(model, tree, fixed=None):
    if fixed is None:
        fixed = {}
    if 'leaf' in tree:
        lf = tree['leaf']
        ff = {int(k): int(v) for k, v in lf['fixed'].items()}
        for k, v in ff.items():
            assert k in fixed and fixed[k] == v, ('leaf fixes non-path var', k, fixed, ff)
        lb = check_dual(model, fixed, lf['dual'])
        assert lb > F(-1), ('leaf bound', lb)
        assert lb == F(lf['lb']), (lb, lf['lb'])
        return lb
    z = int(tree['branch'])
    return min(verify_tree(model, tree['0'], {**fixed, z: 0}),
               verify_tree(model, tree['1'], {**fixed, z: 1}))


def main():
    root = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..'))
    data = json.load(open(os.path.join(root, '.ultramath/smxw5r45s/m3/certs/q9_conc_trees.json')))
    minlb = None
    for rec in data['trees']:
        q, n = rec['q'], rec['n']
        m = build(q, n)
        lb = verify_tree(m, rec['tree'])
        assert lb == F(rec['lb']) and lb > F(-1)
        print(f'q={q} n={n}: verified lb={lb}')
        if minlb is None or lb < minlb:
            minlb = lb
    print('q9 concentrated independent audit PASSED; min lb =', minlb)


if __name__ == '__main__':
    main()

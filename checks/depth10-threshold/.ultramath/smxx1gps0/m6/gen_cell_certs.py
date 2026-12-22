#!/usr/bin/env python3
"""Generate exact rational dual certificates for the cell-wise type-window
relaxation on selected profiles (q=10,n=3) where it strictly improves on the
cell-free bound C_T(p).  Float HiGHS is used only to propose duals; every
dual is verified exactly in fractions.Fraction before writing."""
import sys, os, json, gzip
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import tw_model as tw

DENS = (10**3, 10**4, 10**5, 10**6, 10**7, 10**8, 10**9, 10**10,
        10**12, 10**15, 10**18)


def solve_float(model):
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import csr_matrix
    rows = model['rows']; N = model['N']; nr = len(rows)
    if N == 0:
        return float(model['const']), []
    data = []; ri = []; ci = []; ub = np.zeros(nr)
    for i, (d, u) in enumerate(rows):
        for k, v in d.items():
            ri.append(i); ci.append(k); data.append(float(v))
        ub[i] = float(u)
    A = csr_matrix((data, (ri, ci)), shape=(nr, N)).tocsc()
    c = np.array([float(x) for x in model['c']])
    res = linprog(c, A_ub=A, b_ub=ub, bounds=[(0, None)] * N, method='highs')
    if not res.success:
        return None, None
    return float(model['const']) + res.fun, list(res.ineqlin.marginals)


def verify_dual(model, y_sparse):
    N = model['N']; acc = {}; dobj = F(0); seen = set()
    for ri, num, den in y_sparse:
        if ri in seen:
            raise AssertionError(('dup', ri))
        seen.add(ri)
        yi = F(num, den)
        if yi > 0:
            raise AssertionError(('pos', ri, yi))
        d, ub = model['rows'][ri]
        dobj += yi * F(ub)
        for k, a in d.items():
            acc[k] = acc.get(k, F(0)) + yi * F(a)
    for k in range(N):
        if acc.get(k, F(0)) > model['c'][k]:
            raise AssertionError(('infeas', k, acc.get(k, F(0)), model['c'][k]))
    return model['const'] + dobj


def try_dual(model, marg, target=None):
    if marg is None:
        return None, None
    for den in DENS:
        y = []
        for i, v in enumerate(marg):
            if abs(v) < 1e-12:
                yi = F(0)
            else:
                yi = F(float(v)).limit_denominator(den)
            if yi != 0:
                y.append([i, yi.numerator, yi.denominator])
        try:
            lb = verify_dual(model, y)
            if target is not None and lb < target:
                continue
            return y, lb
        except AssertionError:
            continue
    return None, None


def main():
    qs = [10]
    profiles = [
        (tuple([2, 1] + [0] * 7), 10, 3),
        (tuple([2, 0, 1] + [0] * 6), 10, 3),
        (tuple([2, 0, 0, 1] + [0] * 5), 10, 3),
    ]
    outpath = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                           'certs', 'cell_improved_q10_n3.jsonl.gz')
    recs = []
    for p, q, n in profiles:
        cache = tw.profile_cache(p, q)
        # cell-free reference value from copied m4 certs
        cf = None
        with gzip.open(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                    'certs', 'type_q10_n3.jsonl.gz'), 'rt') as f:
            for line in f:
                r = json.loads(line)
                if tuple(r['p']) == p:
                    cf = F(r['lb'][0], r['lb'][1])
        assert cf is not None, p
        cell_vals = []
        for (lam, mu, openf) in tw.cells(q):
            m = tw.model(p, q, lam, mu, openf, cache=cache)
            v, marg = solve_float(m)
            if v is None:
                # infeasible/bounded model: fall back to cell-free dual
                y = None; lb = None
            else:
                y, lb = try_dual(m, marg)
            if y is None:
                raise RuntimeError(('dual fail', p, lam, mu, openf, v))
            recs.append({"q": q, "n": n, "p": list(p), "lam": [lam.numerator, lam.denominator],
                         "mu": [mu.numerator, mu.denominator], "op": 1 if openf else 0,
                         "y": y, "lb": [lb.numerator, lb.denominator]})
            cell_vals.append(lb)
        print('profile', p, 'cellfree', cf, 'cellmin', min(cell_vals),
              'improvement', min(cell_vals) - cf, flush=True)
    with gzip.open(outpath, 'wt') as f:
        for r in recs:
            f.write(json.dumps(r, separators=(',', ':')) + '\n')
    print('wrote', outpath, 'records', len(recs))


if __name__ == '__main__':
    main()

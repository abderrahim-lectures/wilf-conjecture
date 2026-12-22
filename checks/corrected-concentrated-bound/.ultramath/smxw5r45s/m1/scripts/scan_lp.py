#!/usr/bin/env python3
"""Float LP oracle scan of q=8 LP relaxation (no C) over profiles/cells.
Prints negative-margin cases (lower+1 <= 0) and mins. Not a proof."""
import sys, time, json
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
from q8model import build_model, all_profiles, cell_list, Q

def solve_float(model):
    c = np.array([float(x) for x in model['c']])
    N = len(c)
    const = float(model['const'])
    if N == 0:
        return const, []
    rows = model['rows']
    M = len(rows)
    A = np.zeros((M, N)); b = np.zeros(M)
    for i, (d, ub) in enumerate(rows):
        for k, v in d.items():
            A[i, k] = float(v)
        b[i] = float(ub)
    res = linprog(c, A_ub=A, b_ub=b, bounds=[(0, None)] * N, method='highs')
    if not res.success:
        raise RuntimeError(res.message)
    return const + res.fun, res.ineqlin.marginals

def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    conc_only = (len(sys.argv) > 2 and sys.argv[2] == 'conc')
    t0 = time.time()
    worst = []
    cnt = 0
    for n in range(3, nmax + 1):
        profiles = [(n,) + (0,)*(Q-3)] if conc_only else list(all_profiles(n))
        cells = cell_list()
        nbad = 0; minv = None
        for p in profiles:
            for (lam, mu, op) in cells:
                m = build_model(p, lam, mu, op, with_C=False)
                val, y = solve_float(m)
                cnt += 1
                if minv is None or val < minv[0]:
                    minv = (val, p, str(lam), str(mu), op)
                if val + 1 <= 1e-7:
                    nbad += 1
                    if len(worst) < 200:
                        worst.append((val, n, p, str(lam), str(mu), op))
        print(f'n={n}: profiles={len(profiles)} cases={len(profiles)*len(cells)} bad={nbad} min={minv} elapsed={time.time()-t0:.1f}s', flush=True)
    print('WORST CASES (first 200 bad):')
    for w in sorted(worst)[:50]:
        print(w)

if __name__ == '__main__':
    main()

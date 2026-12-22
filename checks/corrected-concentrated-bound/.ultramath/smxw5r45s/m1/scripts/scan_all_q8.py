#!/usr/bin/env python3
"""Parallel float LP scan of q=8 all profiles n=3..8, all cells, no (C)."""
import sys, time, json, os
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
from multiprocessing import Pool
from q8model import *

def solve_float(model):
    c = np.array([float(x) for x in model['c']]); N = len(c); const = float(model['const'])
    if N == 0: return const
    rows = model['rows']; M = len(rows)
    A = np.zeros((M, N)); b = np.zeros(M)
    for i, (d, ub) in enumerate(rows):
        for k, v in d.items(): A[i, k] = float(v)
        b[i] = float(ub)
    res = linprog(c, A_ub=A, b_ub=b, bounds=[(0, None)]*N, method='highs')
    if not res.success: raise RuntimeError(res.message)
    return const + res.fun

def work(args):
    p, cells = args
    out = []
    minv = None
    for (lam, mu, op) in cells:
        m = build_model(p, lam, mu, op, with_C=False)
        v = solve_float(m)
        rec = (v, p, str(lam), str(mu), op, m['N'])
        if minv is None or v < minv[0]: minv = rec
        if v + 1 <= 1e-7:
            out.append(rec)
    return minv, out

def main():
    nlo = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    nhi = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    cells = cell_list()
    tasks = []
    for n in range(nlo, nhi + 1):
        for p in all_profiles(n):
            tasks.append((p, cells))
    t0 = time.time()
    allbad = []
    mins = []
    with Pool(4) as pool:
        for i, (minv, bad) in enumerate(pool.imap_unordered(work, tasks, chunksize=4)):
            mins.append(minv); allbad.extend(bad)
            if (i + 1) % 200 == 0:
                print(f'{i+1}/{len(tasks)} elapsed {time.time()-t0:.1f}s bad {len(allbad)}', flush=True)
    print('DONE', len(tasks), 'profiles', 'elapsed', time.time()-t0, 'bad cases', len(allbad))
    allbad.sort()
    print('BAD CASES:')
    for r in allbad[:100]:
        print(r)
    mins.sort()
    print('MIN PER PROFILE (top 20):')
    for r in mins[:20]:
        print(r)

if __name__ == '__main__':
    main()

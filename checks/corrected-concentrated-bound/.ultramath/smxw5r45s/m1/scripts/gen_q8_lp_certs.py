#!/usr/bin/env python3
"""Generate exact rational LP dual certificates for q=8, n in [nlo,nhi],
all general profiles p_7=0 and all 36 alpha-cells (no (C)).
Outputs JSONL records:
 {"n":..,"p":[..],"lam":"a/b","mu":"c/d","op":0/1,
  "y":[[row_idx,num,den],...],"lower_num":..,"lower_den":..}
Bad cases (no dual with lower > -1) are written to a separate list/file.
"""
import sys, os, json, time
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
from multiprocessing import Pool
from q8model import build_model, all_profiles, cell_list, Q

DENS = (10**3, 10**4, 10**5, 10**6, 10**7, 10**9, 10**12)

def solve_float_dual(model):
    N = len(model['c']); const = float(model['const'])
    if N == 0:
        return const, []
    rows = model['rows']; M = len(rows)
    A = np.zeros((M, N)); b = np.zeros(M)
    for i, (d, ub) in enumerate(rows):
        for k, v in d.items(): A[i, k] = float(v)
        b[i] = float(ub)
    c = np.array([float(x) for x in model['c']])
    res = linprog(c, A_ub=A, b_ub=b, bounds=[(0, None)] * N, method='highs')
    if not res.success:
        return None, None
    return const + res.fun, res.ineqlin.marginals

def exact_check(model, y):
    N = len(model['c']); M = len(model['rows'])
    acc = [F(0)] * N
    dual = F(0)
    for i, yi in enumerate(y):
        if yi == 0: continue
        if yi > 0: return None, ('sign', i)
        d, ub = model['rows'][i]
        for k, v in d.items():
            acc[k] += yi * v
        dual += yi * ub
    c = model['c']
    for k in range(N):
        if acc[k] > c[k]: return None, ('infeas', k, acc[k], c[k])
    return model['const'] + dual, None

def try_dual(model, marginals):
    if marginals is None: return None, None, None
    for den in DENS:
        y = [F(float(v)).limit_denominator(den) if abs(v) > 1e-11 else F(0) for v in marginals]
        lb, err = exact_check(model, y)
        if lb is not None and lb > -1:
            return y, lb, den
    return None, None, None

def work(args):
    p, cells = args
    out = []; bad = []
    for lam, mu, op in cells:
        m = build_model(p, lam, mu, op, with_C=False)
        v, marg = solve_float_dual(m)
        if marg is None:
            bad.append(dict(p=list(p), lam=str(lam), mu=str(mu), op=int(op),
                            reason='lp_fail'))
            continue
        y, lb, den = try_dual(m, marg)
        if y is None:
            # record float value and reason
            bad.append(dict(p=list(p), lam=str(lam), mu=str(mu), op=int(op),
                            reason='bad' if v is not None and v <= -1 + 1e-6 else 'exact_fail',
                            float_val=v))
        else:
            nz = [[i, yi.numerator, yi.denominator] for i, yi in enumerate(y) if yi != 0]
            out.append(dict(n=m['n'], p=list(p), lam=str(lam), mu=str(mu), op=int(op),
                            y=nz, lower_num=lb.numerator, lower_den=lb.denominator))
    return p, out, bad

def main():
    nlo = int(sys.argv[1]); nhi = int(sys.argv[2])
    outdir = sys.argv[3] if len(sys.argv) > 3 else 'certs'
    os.makedirs(outdir, exist_ok=True)
    cells = cell_list()
    tasks = []
    for n in range(nlo, nhi + 1):
        for p in all_profiles(n):
            tasks.append((p, cells))
    t0 = time.time()
    outfn = f'{outdir}/q8_lp_n{nlo}_{nhi}.jsonl'
    badfn = f'{outdir}/q8_lp_bad_n{nlo}_{nhi}.json'
    nout = 0
    with open(outfn, 'w') as fout, Pool(4) as pool:
        for i, (p, out, bad) in enumerate(pool.imap_unordered(work, tasks, chunksize=1)):
            for rec in out:
                fout.write(json.dumps(rec, separators=(',', ':')) + '\n')
                nout += 1
            if bad:
                with open(badfn, 'a') as fb:
                    for b in bad: fb.write(json.dumps(b) + '\n')
            if (i + 1) % 50 == 0:
                print(f'{i+1}/{len(tasks)} profiles, {nout} certs, elapsed {time.time()-t0:.1f}s', flush=True)
    print('DONE profiles', len(tasks), 'certs', nout, 'time %.1f' % (time.time() - t0), flush=True)

if __name__ == '__main__':
    main()

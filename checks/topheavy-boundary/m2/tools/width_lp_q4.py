#!/usr/bin/env python3
"""Stage-2 generator: add per-level offset-interval bounds x_{tau,j} <= width
to the sharpened-window row-level Hilbert/Macaulay LP, on the 21,272 rows
that survived stage 1 (data/sharp_feasible_*.txt).

Exact Fraction re-check before saving; independent verifier work/verify_sharp.py.
"""
import argparse
import glob
import gzip
import json
import os
import re
import sys
import time
from fractions import Fraction as F

import numpy as np
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
M3 = '/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/.ultramath/smxxgjycj/m3/work'
sys.path.insert(0, M3)
from analytic_core import build_model, exact_check_cert, parse_row

DATA = os.path.join(HERE, '..', 'data')
OUT = os.path.join(HERE, '..', 'data')
CELLS = [(5, 25), (5, 26), (5, 27), (5, 28), (5, 29), (5, 30),
         (6, 29), (6, 30), (6, 31), (6, 32)]


def dense_matrices(model):
    N = model['N']; meq = model['meq']
    Aeq = np.zeros((meq, N))
    beq = np.array(model['beq'], dtype=float)
    for j in range(meq):
        for vi, coef in model['eq_data'][j].items():
            Aeq[j, vi] = float(coef)
    mub = len(model['rows_data'])
    Aub = np.zeros((mub, N))
    bub = np.array(model['row_ub'], dtype=float)
    for ri, d in enumerate(model['rows_data']):
        for vi, coef in d.items():
            Aub[ri, vi] = float(coef)
    return Aeq, beq, Aub, bub


def feasible(model):
    N = model['N']
    if N == 0:
        return all(v == 0 for v in model['beq'])
    Aeq, beq, Aub, bub = dense_matrices(model)
    res = linprog(np.zeros(N), A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq,
                  bounds=(0, None), method='highs')
    return res.status == 0


def propose_dual(model):
    N = model['N']
    if N == 0:
        return None
    meq = model['meq']
    Aeq, beq, Aub, bub = dense_matrices(model)
    mub = Aub.shape[0]
    C1 = np.hstack([-Aeq.T, Aeq.T, -Aub.T])
    c2 = np.concatenate([beq, -beq, bub])
    res = linprog(np.zeros(2 * meq + mub), A_ub=C1, b_ub=np.zeros(N),
                  A_eq=c2.reshape(1, -1), b_eq=np.array([-1.0]),
                  bounds=(0, None), method='highs')
    if res.status != 0:
        return None
    yf = res.x[:meq] - res.x[meq:2 * meq]
    zf = res.x[2 * meq:]
    dens = [1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20, 30, 50, 100, 300, 1000,
            10**4, 10**5, 10**6, 10**8, 10**9]
    for D in dens:
        y = [F(float(v)).limit_denominator(D) for v in yf]
        z = {}
        ok = True
        for ri, v in enumerate(zf):
            fv = F(float(v)).limit_denominator(D)
            if fv < 0:
                ok = False; break
            if fv != 0:
                z[ri] = fv
        if not ok:
            continue
        good, info = exact_check_cert(model, y, z)
        if good:
            return y, z
    return None


def label_to_json(x):
    if isinstance(x, tuple):
        return [label_to_json(y) for y in x]
    return x


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--cells', default='')
    ap.add_argument('--maxrows', type=int, default=0)
    ap.add_argument('--no-certs', action='store_true')
    ap.add_argument('--quiet', action='store_true')
    args = ap.parse_args()
    cells = CELLS
    if args.cells:
        cells = [tuple(map(int, tok.split(':'))) for tok in args.cells.split(',')]
    summary = {}
    t0 = time.time()
    for q, L in cells:
        infile = os.path.join(DATA, f'q{q}_L{L}_sharp_feasible.txt')
        rows = [list(map(int, ln.split())) for ln in open(infile)
                if ln.strip() and len(ln.split()) >= 2 * q + 6]
        if args.maxrows:
            rows = rows[:args.maxrows]
        out_resid = os.path.join(DATA, f'q{q}_L{L}_width_feasible.txt')
        out_cert = os.path.join(DATA, f'q{q}_L{L}_width_farkas.jsonl.gz')
        out_fail = os.path.join(DATA, f'q{q}_L{L}_width_fail.txt')
        nfeas = ncert = nfail = 0
        fail_rows = []
        tcell = time.time()
        with open(out_resid, 'w') as fres, \
                (gzip.open(out_cert, 'wt') if not args.no_certs else open(os.devnull, 'w')) as fcert:
            for idx, t in enumerate(rows):
                row = parse_row(t, q)
                model = build_model(q, row['alpha'], row['p'], row['aq'],
                                    row['m'], row['rho'], sharpen=True,
                                    use_width=True)
                if feasible(model):
                    nfeas += 1
                    fres.write(' '.join(map(str, t)) + '\n')
                    continue
                if args.no_certs:
                    ncert += 1
                    continue
                cert = propose_dual(model)
                if cert is None:
                    nfail += 1
                    fail_rows.append(t)
                    continue
                y, z = cert
                rec = {
                    'q': q, 'L': row['L'], 'alpha': list(row['alpha']),
                    'p': list(row['p']), 'aq': row['aq'], 'm': row['m'],
                    'rho': row['rho'],
                    'y': [[v.numerator, v.denominator] for v in y],
                    'zlabel': [[label_to_json(model['row_labels'][ri]),
                                v.numerator, v.denominator]
                               for ri, v in sorted(z.items())],
                }
                fcert.write(json.dumps(rec, separators=(',', ':')) + '\n')
                ncert += 1
                if not args.quiet and (idx + 1) % 500 == 0:
                    print(f'  q={q} L={L} {idx+1}/{len(rows)} feas={nfeas} cert={ncert} fail={nfail} '
                          f'time={time.time()-tcell:.1f}s', flush=True)
        with open(out_fail, 'w') as ff:
            for t in fail_rows:
                ff.write(' '.join(map(str, t)) + '\n')
        summary[f'q{q}_L{L}'] = dict(rows=len(rows), feasible=nfeas,
                                     certified=ncert, failed=nfail)
        print(f'DONE q={q} L={L} rows={len(rows)} feasible={nfeas} '
              f'certified={ncert} failed={nfail} time={time.time()-tcell:.1f}s',
              flush=True)
    print(f"TOTAL rows={sum(v['rows'] for v in summary.values())} "
          f"feasible={sum(v['feasible'] for v in summary.values())} "
          f"certified={sum(v['certified'] for v in summary.values())} "
          f"failed={sum(v['failed'] for v in summary.values())} "
          f"time={time.time()-t0:.1f}s")
    with open(os.path.join(OUT, 'width_lp_summary.json'), 'w') as f:
        json.dump(summary, f, indent=2, sort_keys=True)
    return 0


if __name__ == '__main__':
    sys.exit(main())

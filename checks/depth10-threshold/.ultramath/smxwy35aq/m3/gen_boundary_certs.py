#!/usr/bin/env python3
"""Generate exact rational dual certificates for the residual support-{1,2}
profiles (p_j=0 for j>=3, p_2>=1) at n in {q-1,q}, q=11,12.

Float LP (HiGHS via scipy) is used only as a discovery oracle; every stored
dual is re-verified exactly in Fraction arithmetic before being written.
"""
import sys, os, json, gzip, time, argparse
from math import comb
from fractions import Fraction as F
from multiprocessing import Pool
import numpy as np
from scipy.optimize import linprog
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import model_boundary as MB
sys.path.insert(0, '/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo/research/corrected-general-q10/m6_ext/scripts')
from exact_basis import exact_basis_cert

DENS = (10**3, 10**4, 10**5, 10**6, 10**7, 10**9, 10**12)

def solve_float(model):
    N = model['N']; const = float(model['const'])
    if N == 0:
        return const, []
    rows = model['rows']; MM = len(rows)
    A = np.zeros((MM, N)); b = np.zeros(MM)
    for i, (d, ub) in enumerate(rows):
        for k, v in d.items():
            A[i, k] = float(v)
        b[i] = float(ub)
    c = np.array([float(x) for x in model['c']])
    res = linprog(c, A_ub=A, b_ub=b, bounds=[(0, None)]*N, method='highs')
    if not res.success:
        return None, None
    return const + res.fun, res.ineqlin.marginals

def verify_dual(model, y_sparse, target=F(-1)):
    N = model['N']; MM = len(model['rows'])
    acc = {}; dobj = F(0); seen = set()
    for ri, num, den in y_sparse:
        if ri in seen:
            raise AssertionError(('dup', ri))
        seen.add(ri)
        yi = F(num, den)
        if yi > 0:
            raise AssertionError(('positive dual', ri, yi))
        d, ub = model['rows'][ri]
        dobj += yi*F(ub)
        for k, a in d.items():
            acc[k] = acc.get(k, F(0)) + yi*F(a)
    for k in range(N):
        if acc.get(k, F(0)) > model['c'][k]:
            raise AssertionError(('dual infeasible', k, acc.get(k, F(0)), model['c'][k]))
    lb = F(model['const']) + dobj
    if lb <= target:
        raise AssertionError(('bound too small', lb, target))
    return lb

def try_dual(model, marg, target):
    if marg is None:
        return None, None
    for den in DENS:
        y = [F(float(v)).limit_denominator(den) if abs(v) > 1e-11 else F(0) for v in marg]
        yp = [[i, yi.numerator, yi.denominator] for i, yi in enumerate(y) if yi != 0]
        try:
            lb = verify_dual(model, yp, target)
        except AssertionError:
            continue
        return yp, lb
    return None, None

def support12_profiles(q, n):
    """p_1+p_2=n, p_1>=1, p_2>=1; p_j=0 for j>=3 (p length q-1)."""
    out = []
    for p2 in range(1, n):
        p1 = n - p2
        out.append(tuple([p1, p2] + [0]*(q-3)))
    return out

def work_profile(args):
    q, n, p, cells = args
    shift = MB.Phi(q, n) - MB.Bfun(q, n)
    out = []; bad = []
    for lam, mu, op in cells:
        model = MB.build_model(p, lam, mu, op, q)
        # target for L_Phi is -1 - shift?  We need L_B = L_Phi+shift > -1,
        # equivalently L_Phi > -1-shift.  Verify target F(-1)-shift + eps:
        target = F(-1) - shift
        # verify_dual checks lb > target; strict inequality.  Use target = -1-shift.
        v, marg = solve_float(model)
        y = None; lb = None
        if marg is not None:
            y, lb = try_dual(model, marg, target)
        if y is None:
            try:
                y, lb = exact_basis_cert(model, verify_dual, target)
            except Exception as e:
                bad.append(dict(q=q, n=n, p=list(p), lam=str(lam), mu=str(mu), op=int(op), err=str(e)))
                continue
        lbB = lb + shift
        if not (lbB > F(-1)):
            bad.append(dict(q=q, n=n, p=list(p), lam=str(lam), mu=str(mu), op=int(op), err='lbB<=-1', lbB=str(lbB)))
            continue
        out.append(dict(q=q, n=n, p=list(p), lam=str(lam), mu=str(mu), op=int(op),
                        y=y, lb=[lb.numerator, lb.denominator],
                        lbB=[lbB.numerator, lbB.denominator]))
    return (q, n, p, out, bad)

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', required=True)
    ap.add_argument('--procs', type=int, default=2)
    a = ap.parse_args()
    tasks = []
    for q in (11, 12):
        cells = MB.cell_list(q)
        for n in (q-1, q):
            for p in support12_profiles(q, n):
                tasks.append((q, n, p, cells))
    print('profiles', len(tasks), 'cases', sum(len(t[3]) for t in tasks), flush=True)
    t0 = time.time(); ncert = 0; nbad = 0; done = 0
    with gzip.open(a.out, 'wt') as fout, Pool(a.procs) as pool:
        for q, n, p, out, bad in pool.imap_unordered(work_profile, tasks, chunksize=1):
            done += 1
            for rec in out:
                fout.write(json.dumps(rec, separators=(',', ':')) + '\n'); ncert += 1
            nbad += len(bad)
            if bad:
                print('BAD', bad[:2], flush=True)
            if done % 5 == 0 or done == len(tasks):
                print(f'profiles {done}/{len(tasks)} certs {ncert} bad {nbad} elapsed {time.time()-t0:.1f}s', flush=True)
    print('DONE certs', ncert, 'bad', nbad, 'time %.1f' % (time.time()-t0), flush=True)
    if nbad:
        raise SystemExit(1)

if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Generate exact rational dual certificates for W_0(S) >= B_10(n) at q=10,
p_9=0, 3<=n<=9, all profiles and all 56 rho/m cells.
Usage: python3 gen_q10.py nlo nhi out.jsonl [ncpu] [split_index split_mod]"""
import sys, os, json, time
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction as F
from multiprocessing import Pool
from q10_core import *

DENS = (10**3, 10**4, 10**5, 10**6, 10**7, 10**9, 10**12)

def solve_float_dual(model):
    N = model['N']; const = float(model['const'])
    if N == 0: return const, []
    rows = model['rows']; M = len(rows)
    A = np.zeros((M, N)); b = np.zeros(M)
    for i, (d, ub) in enumerate(rows):
        for k, v in d.items(): A[i, k] = float(v)
        b[i] = float(ub)
    c = np.array([float(x) for x in model['cvec']])
    res = linprog(c, A_ub=A, b_ub=b, bounds=[(0, None)]*N, method='highs')
    if not res.success: return None, None
    return const + res.fun, res.ineqlin.marginals

def try_dual(model, marg, target):
    if marg is None: return None, None
    for den in DENS:
        y = [F(float(v)).limit_denominator(den) if abs(v) > 1e-11 else F(0) for v in marg]
        yp = [[i, yi.numerator, yi.denominator] for i, yi in enumerate(y) if yi != 0]
        try:
            lb = verify_dual(model, yp, target)
        except AssertionError:
            continue
        return yp, lb
    return None, None

def active_dual_fallback(model):
    import sympy as sp
    rows = model['rows']; N = model['N']; M = len(rows)
    A = np.zeros((M, N)); b = np.zeros(M)
    for i, (d, ub) in enumerate(rows):
        for k, v in d.items(): A[i, k] = float(v)
        b[i] = float(ub)
    c = np.array([float(x) for x in model['cvec']])
    res = linprog(c, A_ub=A, b_ub=b, bounds=[(0, None)]*N, method='highs')
    if not res.success: return None, None
    x = res.x; yf = res.ineqlin.marginals
    supp = [i for i in range(M) if abs(yf[i]) > 1e-9]
    pos = [k for k in range(N) if x[k] > 1e-9]
    if not pos: return None, None
    Mmat = sp.Matrix([[sp.Rational(F(rows[i][0].get(k, 0)).numerator,
                                    F(rows[i][0].get(k, 0)).denominator)
                       for i in supp] for k in pos])
    rvec = sp.Matrix([sp.Rational(F(model['cvec'][k]).numerator,
                                  F(model['cvec'][k]).denominator) for k in pos])
    sols = list(sp.linsolve((Mmat, rvec)))
    if not sols: return None, None
    sol = sols[0]
    free = sorted(list(set().union(*[v.free_symbols for v in sol])), key=str) if any(v.free_symbols for v in sol) else []
    subs0 = {s: sp.Integer(0) for s in free}
    y0 = [F(0)] * M; V = []
    for idx, i in enumerate(supp):
        val = sol[idx].subs(subs0)
        y0[i] = F(int(val.p), int(val.q))
    for s in free:
        vec = [F(0)] * M
        for idx, i in enumerate(supp):
            val = sp.diff(sol[idx], s).subs(subs0)
            vec[i] = F(int(val.p), int(val.q))
        V.append(vec)
    K = len(free)
    ATV = [[F(0) for _ in range(K)] for _ in range(N)]
    ATy0 = [F(0)] * N
    for i, (d, ub) in enumerate(rows):
        for k, v in d.items():
            vv = F(v); ATy0[k] += vv * y0[i]
            for f in range(K): ATV[k][f] += vv * V[f][i]
    if K == 0:
        y = y0
        if any(yi > 0 for yi in y): return None, None
        yp = [[i, yi.numerator, yi.denominator] for i, yi in enumerate(y) if yi != 0]
        try:
            lb = verify_dual(model, yp, F(-10**18)); return yp, lb
        except AssertionError:
            return None, None
    Arows = []; brows = []
    for k in range(N):
        Arows.append([float(ATV[k][f]) for f in range(K)] + [1.0])
        brows.append(float(F(model['cvec'][k]) - ATy0[k]))
    for i in range(M):
        Arows.append([float(V[f][i]) for f in range(K)] + [0.0])
        brows.append(float(-y0[i]))
    rr = linprog([0.0]*K + [-1.0], A_ub=np.array(Arows), b_ub=np.array(brows),
                 bounds=[(-1e6, 1e6)]*K + [(None, None)], method='highs')
    if not rr.success: return None, None
    alpha_float = rr.x[:K]
    for D in (10**4, 10**5, 10**6, 10**7):
        alpha = [F(float(a)).limit_denominator(D) for a in alpha_float]
        y = [y0[i] + sum(alpha[f]*V[f][i] for f in range(K)) for i in range(M)]
        if any(yi > 0 for yi in y): continue
        yp = [[i, yi.numerator, yi.denominator] for i, yi in enumerate(y) if yi != 0]
        try:
            lb = verify_dual(model, yp, F(-10**18)); return yp, lb
        except AssertionError:
            continue
    return None, None

CELLS = None
def work(args):
    p, cells = args
    n = sum(p); shift = Phi(Q, n) - Bfun(Q, n)
    out = []; bad = []
    for lam, mu, op in cells:
        m = build_exact(p, lam, mu, op, Q)
        v, marg = solve_float_dual(m)
        yp, lb = try_dual(m, marg, F(-1) - shift)
        if yp is None:
            yp, lb = active_dual_fallback(m)
        if yp is None:
            bad.append(dict(n=n, p=list(p), lam=str(lam), mu=str(mu), op=int(op),
                            float_val=v, reason='no_dual'))
        else:
            out.append(dict(n=n, p=list(p), lam=str(lam), mu=str(mu), op=int(op),
                            y=yp, lower_num=lb.numerator, lower_den=lb.denominator))
    return p, out, bad

def main():
    nlo = int(sys.argv[1]); nhi = int(sys.argv[2]); outfn = sys.argv[3]
    ncpu = int(sys.argv[4]) if len(sys.argv) > 4 else 4
    split_idx = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    split_mod = int(sys.argv[6]) if len(sys.argv) > 6 else 1
    global CELLS
    CELLS = cell_list(Q)
    tasks = []
    for n in range(nlo, nhi+1):
        for idx, p in enumerate(all_profiles(n, Q)):
            if idx % split_mod == split_idx:
                tasks.append((p, CELLS))
    print('Q', Q, 'tasks', len(tasks), 'cells', len(CELLS), 'out', outfn, flush=True)
    t0 = time.time(); nout = 0; allbad = []
    with open(outfn, 'w') as fout, Pool(ncpu) as pool:
        for i, (p, out, bad) in enumerate(pool.imap_unordered(work, tasks, chunksize=1)):
            for rec in out:
                fout.write(json.dumps(rec, separators=(',', ':')) + '\n'); nout += 1
            allbad.extend(bad)
            if bad: print('BAD', bad[:2], flush=True)
            if (i+1) % 100 == 0:
                print(f'{i+1}/{len(tasks)} profiles {nout} certs bad {len(allbad)} elapsed {time.time()-t0:.0f}s', flush=True)
    print('DONE profiles', len(tasks), 'certs', nout, 'bad', len(allbad), 'time %.1f' % (time.time()-t0), flush=True)

if __name__ == '__main__': main()

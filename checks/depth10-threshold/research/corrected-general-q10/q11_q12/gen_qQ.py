#!/usr/bin/env python3
"""Generate exact rational dual certificates for the Q-parameterised base
relaxation (profiles p_1..p_{Q-2}, p_1>=1, sum=n, p_{Q-1}=0; all Farey cells
of denominators <= Q-1)."""
import sys, os, json, gzip, time, argparse
from fractions import Fraction as F
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import models_Q as M

DENS = (10**2, 10**3, 10**4, 10**5, 10**6, 10**7, 10**8, 10**9, 10**12, 10**15)

def exact_verify(model, y):
    rows = model['rows']
    acc = {}; dobj = F(0)
    seen = set()
    for ri, num, den in y:
        if ri in seen: raise AssertionError(('dup', ri))
        seen.add(ri)
        if num > 0: raise AssertionError(('pos', ri))
        yi = F(num, den)
        d, ub = rows[ri]
        dobj += yi * F(ub)
        for k, a in d.items():
            nv = acc.get(k, F(0)) + yi * F(a)
            if nv: acc[k] = nv
            elif k in acc: del acc[k]
    for k, v in acc.items():
        if v > model['c'][k]:
            raise AssertionError(('infeasible', k, v, model['c'][k]))
    return model['const'] + dobj

def rationalize(model, marg, target):
    raw = [0.0 if abs(float(v)) < 1e-11 else float(v) for v in marg]
    for v in raw:
        if v > 1e-9:
            return None, None
    for D in DENS:
        y = []
        for i, v in enumerate(raw):
            if v == 0.0: continue
            qv = F(v).limit_denominator(D)
            if qv > 0: qv = F(0)
            if qv != 0:
                y.append([i, int(qv.numerator), int(qv.denominator)])
        try:
            lb = exact_verify(model, y)
            if lb > target:
                return y, lb
        except AssertionError:
            continue
    return None, None

def work(args):
    q, n, p, cells = args
    cache = M.profile_cache(p, q)
    shift = M.Phi(q, n) - M.Bfun(q, n)
    target = F(-1) - shift
    out = []; bad = []
    for (lam, mu, op) in cells:
        model = M.base_model(p, lam, mu, op, q, cache=cache)
        val, marg = M.solve_float(model)
        y = lb = None
        if marg is not None:
            y, lb = rationalize(model, marg, target)
        if y is None:
            bad.append(dict(q=q, n=n, p=list(p), lam=str(lam), mu=str(mu), op=int(op),
                            float_val=None if val is None else float(val)))
        else:
            out.append(dict(q=q, n=n, p=list(p), lam=str(lam), mu=str(mu), op=int(op),
                            y=y, lb=[int(lb.numerator), int(lb.denominator)]))
    return out, bad

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--q', type=int, required=True)
    ap.add_argument('--nlo', type=int, required=True)
    ap.add_argument('--nhi', type=int, required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--procs', type=int, default=2)
    ap.add_argument('--bad', default=None)
    a = ap.parse_args()
    cells = M.cell_list(a.q)
    tasks = []
    for n in range(a.nlo, a.nhi + 1):
        for p in M.profiles(n, a.q):
            tasks.append((a.q, n, p, cells))
    t0 = time.time(); ncert = 0; allbad = []; done = 0
    with gzip.open(a.out, 'wt') as fout, Pool(a.procs) as pool:
        for out, bad in pool.imap_unordered(work, tasks, chunksize=2):
            done += 1
            for rec in out:
                fout.write(json.dumps(rec, separators=(',', ':')) + '\n'); ncert += 1
            allbad.extend(bad)
            if bad:
                print('BAD', bad[:2], flush=True)
            if done % 50 == 0 or done == len(tasks):
                print('q=%d n=%d..%d profiles %d/%d certs %d bad %d elapsed %.1fs' % (
                    a.q, a.nlo, a.nhi, done, len(tasks), ncert, len(allbad), time.time() - t0), flush=True)
    print('DONE q=%d profiles %d certs %d bad %d time %.1f' % (a.q, done, ncert, len(allbad), time.time() - t0), flush=True)
    if a.bad:
        json.dump(allbad, open(a.bad, 'w'))

if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Cell-wise exact dual generator for specified q=28 profiles (all 460 cells).

Uses the audited smxy1oera/m5 cell machinery; float LP only as oracle, every
record exact-checked before writing. Checkpointed per cell.
"""
import os, sys, json, time, argparse
from fractions import Fraction as F
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, '.ultamath_dummy'))
sys.path.insert(0, os.path.join(ROOT, '.ultramath/smxy1oera/m5'))
import gen_q as Q
import model_free as MF
import models_Q as MQ
from exact_basis import exact_basis_cert

Q28 = 28
_PROFILES = None
_CACHE = {}

def init_worker(profiles):
    global _CACHE
    for p in profiles:
        _CACHE[p] = MQ.profile_cache(p, Q28)

def do_cell(task):
    p, lam, mu, op = task
    n = sum(p)
    shift = MF.Phi(Q28, n) - MF.Bfun(Q28, n)
    target = F(-1) - shift
    cache = _CACHE.get(p)
    if cache is None:
        cache = MQ.profile_cache(p, Q28); _CACHE[p] = cache
    cm = MQ.base_model(p, lam, mu, op, Q28, cache=cache)
    if all(x >= 0 for x in cm['c']) and F(cm['const']) + shift > -1:
        LBC = F(cm['const']) + shift
        return dict(q=Q28, n=n, p=list(p), mode='cell', lam=str(lam), mu=str(mu),
                    op=int(op), y=[], lb=[int(LBC.numerator), int(LBC.denominator)])
    v, mg = MQ.solve_float(cm)
    y = None; lb = None
    if mg is not None:
        res = Q.G.try_cell_dual(cm, mg, target)
        if res is not None: y, lb = res
    if y is None:
        try:
            def _vdual(mo, yy, tg):
                lbv = Q.G.verify_cell_dual(mo, yy)
                if lbv <= tg:
                    raise AssertionError(('bound', lbv, tg))
                return lbv
            y, lb = exact_basis_cert(cm, _vdual, target)
        except Exception:
            y = None
    if y is None:
        res = Q.dual_repair_cell(cm, target)
        if res is not None: y, lb = res
    if y is None:
        return {'ERR': list(p), 'lam': str(lam), 'mu': str(mu), 'op': int(op)}
    lbB = lb + shift
    if not (lbB > -1):
        return {'ERR': list(p), 'lam': str(lam), 'mu': str(mu), 'op': int(op),
                'lbB': str(lbB)}
    return dict(q=Q28, n=n, p=list(p), mode='cell', lam=str(lam), mu=str(mu),
                op=int(op), y=y, lb=[int(lbB.numerator), int(lbB.denominator)])

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--list', required=True)
    ap.add_argument('--procs', type=int, default=1)
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    progs = [tuple(x['p']) if isinstance(x, dict) else tuple(x) for x in json.load(open(a.list))]
    cells = MQ.cell_list(Q28)
    assert len(cells) == 460
    out = a.out; donef = out + '.done'
    done = set()
    if os.path.exists(donef):
        for l in open(donef):
            if l.strip():
                r = json.loads(l); done.add((tuple(r[0]), r[1], r[2], r[3]))
    tasks = []
    for p in progs:
        for lam, mu, op in cells:
            key = (p, str(lam), str(mu), int(op))
            if key not in done:
                tasks.append((p, lam, mu, op))
    print('profiles', len(progs), 'cells', len(cells), 'todo', len(tasks), flush=True)
    t0 = time.time(); nrec = 0; nerr = 0
    with open(out, 'a') as fo, open(donef, 'a') as fd:
        pool = Pool(a.procs, initializer=init_worker, initargs=(progs,)) if a.procs > 1 else None
        it = pool.imap_unordered(do_cell, tasks, chunksize=1) if pool else (do_cell(t) for t in tasks)
        for i, rec in enumerate(it, 1):
            if 'ERR' in rec:
                nerr += 1; print('ERR', rec, flush=True); continue
            fo.write(json.dumps(rec, separators=(',', ':')) + '\n'); fo.flush(); nrec += 1
            fd.write(json.dumps([list(rec['p']), rec['lam'], rec['mu'], rec['op']]) + '\n'); fd.flush()
            if i % 50 == 0:
                print('progress %d/%d recs=%d err=%d elapsed=%.1f' % (
                    i, len(tasks), nrec, nerr, time.time() - t0), flush=True)
        if pool:
            pool.close(); pool.join()
    print('DONE recs=%d err=%d elapsed=%.1f' % (nrec, nerr, time.time() - t0), flush=True)

if __name__ == '__main__':
    main()

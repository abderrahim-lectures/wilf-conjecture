#!/usr/bin/env python3
"""Cell-parallel exact dual generator for a list of q=28 profiles.
Reads JSONL profiles (q,n,p) from --list; writes cell records for every
profile x 460 Farey cells, checkpointed per cell in --out.done."""
import os, sys, json, time, argparse
from fractions import Fraction as F
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, '.ultramath/smxy1oera/m5'))
import gen_q as Q
import model_free as MF
import models_Q as MQ
Q28 = 28
PROFILES = []
_CACHE = {}
def init_worker(profs):
    global _CACHE
    for p, n in profs:
        _CACHE[p] = MQ.profile_cache(p, Q28)
def do_cell(task):
    p, n, lam, mu, op = task
    shift = F(MF.Phi(Q28, n) - MF.Bfun(Q28, n))
    target = F(-1) - shift
    cm = MQ.base_model(p, lam, mu, op, Q28, cache=_CACHE[p])
    if all(x >= 0 for x in cm['c']) and F(cm['const']) + shift > -1:
        LBC = F(cm['const']) + shift
        return dict(q=Q28, n=n, p=list(p), mode='cell', lam=str(lam), mu=str(mu), op=int(op),
                    y=[], lb=[int(LBC.numerator), int(LBC.denominator)])
    v, mg = MQ.solve_float(cm)
    y = None; lb = None
    if mg is not None:
        res = Q.G.try_cell_dual(cm, mg, target)
        if res is not None: y, lb = res
    if y is None:
        try:
            def _vdual(mo, yy, tg):
                lbv = Q.G.verify_cell_dual(mo, yy)
                if lbv <= tg: raise AssertionError(('bound', lbv, tg))
                return lbv
            y, lb = Q.exact_basis_cert(cm, _vdual, target)
        except Exception:
            y = None
    if y is None:
        res = Q.dual_repair_cell(cm, target)
        if res is not None: y, lb = res
    if y is None:
        return {'ERR': list(p), 'lam': str(lam), 'mu': str(mu), 'op': int(op), 'n': n}
    lbB = lb + shift
    if not (lbB > -1):
        return {'ERR': list(p), 'lam': str(lam), 'mu': str(mu), 'op': int(op), 'lbB': str(lbB)}
    return dict(q=Q28, n=n, p=list(p), mode='cell', lam=str(lam), mu=str(mu), op=int(op),
                y=y, lb=[int(lbB.numerator), int(lbB.denominator)])
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--list', required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--procs', type=int, default=8)
    a = ap.parse_args()
    profs = []
    for l in open(a.list):
        r = json.loads(l); profs.append((tuple(r['p']), r['n']))
    cells = MQ.cell_list(Q28); assert len(cells) == 460
    donef = a.out + '.done'; done = set()
    if os.path.exists(donef):
        for l in open(donef):
            if l.strip():
                r = json.loads(l); done.add((tuple(r[0]), r[1], r[2], r[3]))
    tasks = []
    for p, n in profs:
        for lam, mu, op in cells:
            key = (p, str(lam), str(mu), int(op))
            if key not in done: tasks.append((p, n, lam, mu, op))
    print('cell tasks total', len(profs)*len(cells), 'todo', len(tasks), flush=True)
    t0 = time.time(); nrec = 0; nerr = 0
    with open(a.out, 'a') as fo, open(donef, 'a') as fd:
        with Pool(a.procs, initializer=init_worker, initargs=(profs,)) as pool:
            for i, rec in enumerate(pool.imap_unordered(do_cell, tasks, chunksize=1), 1):
                if 'ERR' in rec:
                    nerr += 1; print('ERR', rec, flush=True); continue
                fo.write(json.dumps(rec, separators=(',', ':')) + '\n'); fo.flush(); nrec += 1
                fd.write(json.dumps([rec['p'], rec['lam'], rec['mu'], rec['op']]) + '\n'); fd.flush()
                if i % 200 == 0:
                    print('cell progress', i, '/', len(tasks), 'recs', nrec, 'err', nerr, 'elapsed %.1f' % (time.time()-t0), flush=True)
    print('CELLS_DONE recs=%d bad=%d elapsed=%.1f' % (nrec, nerr, time.time()-t0), flush=True)
if __name__ == '__main__':
    main()

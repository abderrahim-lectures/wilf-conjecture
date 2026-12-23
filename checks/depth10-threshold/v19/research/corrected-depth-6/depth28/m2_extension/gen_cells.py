#!/usr/bin/env python3
"""Cell-parallel exact dual generator for hard q=28 residual profiles.

Every cell task is independent and every returned record is re-verified
exactly on ALL N variables (Fraction/int only) before being written.
Checkpointed per cell: <out>.done lines [p, lam, mu, op].
"""
import os, sys, json, time, argparse
from multiprocessing import Pool
from fractions import Fraction as F

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, '.ultramath/smxy1oera/m5'))
import gen_q as Q
import m1_gen_certs as G
import model_free as MF
import models_Q as MQ
from exact_basis import exact_basis_cert

def verify_free_allN(model, y, D):
    rows = model['rows']; N = model['N']; c = model['c']
    acc = [0] * N; dobj = 0; seen = set()
    for ri, num in y:
        if ri in seen or ri < 0 or ri >= len(rows): raise AssertionError(('bad row', ri))
        seen.add(ri)
        if num > 0: raise AssertionError(('positive dual', ri, num))
        if num:
            d, ub = rows[ri]; dobj += num * ub
            for k, a in d.items(): acc[k] += num * a
    for k in range(N):
        if acc[k] > D * c[k]: raise AssertionError(('infeasible', k, acc[k], D * c[k]))
    return F(model['const']) + F(dobj, D)

def verify_cell_allN(model, y):
    rows = model['rows']; N = model['N']; c = model['c']
    acc = [F(0)] * N; dobj = F(0); seen = set()
    for ri, num, den in y:
        if ri in seen or ri < 0 or ri >= len(rows): raise AssertionError(('bad row', ri))
        seen.add(ri)
        if den <= 0: raise AssertionError(('bad den', ri, den))
        yi = F(num, den)
        if yi > 0: raise AssertionError(('positive dual', ri, num, den))
        d, ub = rows[ri]; dobj += yi * F(ub)
        for k, a in d.items(): acc[k] += yi * F(a)
    for k in range(N):
        if acc[k] > c[k]: raise AssertionError(('infeasible', k, acc[k], c[k]))
    return model['const'] + dobj

G.verify_free_dual = verify_free_allN
G.verify_cell_dual = verify_cell_allN
G.free_LB = lambda model, y, D, q, n: verify_free_allN(model, y, D) + MF.Phi(q, n) - MF.Bfun(q, n)

Q = 28
_PC = {}
def pcache(p):
    key = tuple(p)
    c = _PC.get(key)
    if c is None:
        c = MQ.profile_cache(p, Q); _PC[key] = c
    return c

def do_cell(task):
    p, lam, mu, op = task
    try:
        n = sum(p)
        shift = F(MF.Phi(Q, n) - MF.Bfun(Q, n))
        target = F(-1) - shift
        cache = pcache(p)
        cm = MQ.base_model(p, lam, mu, op, Q, cache=cache)
        if all(x >= 0 for x in cm['c']):
            lb0 = verify_cell_allN(cm, [])
            if lb0 > target:
                lbB = lb0 + shift
                return (p, lam, mu, op, dict(q=Q, n=n, p=list(p), mode='cell',
                        lam=str(lam), mu=str(mu), op=int(op), y=[],
                        lb=[int(lbB.numerator), int(lbB.denominator)]), None)
        v, mg = MQ.solve_float(cm)
        y = None; lb0 = None
        if mg is not None:
            res = G.try_cell_dual(cm, mg, target)
            if res is not None:
                y, lb0 = res
        if y is None:
            try:
                def _vd(mo, yy, tg):
                    lbv = verify_cell_allN(mo, yy)
                    if lbv <= tg:
                        raise AssertionError(('bound', lbv, tg))
                    return lbv
                y, lb0 = exact_basis_cert(cm, _vd, target)
            except Exception:
                y = None
        if y is None:
            res = Q.dual_repair_cell(cm, target)
            if res is not None:
                y, lb0 = res
        if y is None:
            return (p, lam, mu, op, None, 'no exact dual found')
        lb0 = verify_cell_allN(cm, y)
        lbB = lb0 + shift
        if not (lbB > -1):
            return (p, lam, mu, op, None, 'lbB<=-1 ' + str(lbB))
        rec = dict(q=Q, n=n, p=list(p), mode='cell', lam=str(lam), mu=str(mu),
                   op=int(op), y=y, lb=[int(lbB.numerator), int(lbB.denominator)])
        return (p, lam, mu, op, rec, None)
    except Exception as e:
        return (p, lam, mu, op, None, 'exception ' + repr(e))

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--hard', default=os.path.join(HERE, 'hard_profiles.jsonl'))
    ap.add_argument('--out', default=os.path.join(HERE, 'certs/q28_cells.jsonl'))
    ap.add_argument('--procs', type=int, default=2)
    ap.add_argument('--progress', type=int, default=50)
    a = ap.parse_args()
    os.makedirs(os.path.dirname(os.path.abspath(a.out)), exist_ok=True)
    hard = [json.loads(l) for l in open(a.hard) if l.strip()]
    cells = MQ.cell_list(Q)
    ncell = len(cells)
    print('hard profiles=%d cells/profile=%d tasks=%d procs=%d' %
          (len(hard), ncell, len(hard) * ncell, a.procs), flush=True)
    donef = a.out + '.done'
    done = set()
    if os.path.exists(donef):
        for line in open(donef):
            if line.strip():
                rr = json.loads(line)
                done.add((tuple(rr[0]), rr[1], rr[2], int(rr[3])))
    # drop partial records not in done
    if os.path.exists(a.out):
        keep = []
        for line in open(a.out):
            if line.strip():
                rr = json.loads(line)
                k = (tuple(rr['p']), rr['lam'], rr['mu'], int(rr['op']))
                if k in done:
                    keep.append(line.rstrip('\n'))
        with open(a.out, 'w') as f:
            for line in keep:
                f.write(line + '\n')
    tasks = []
    for r in hard:
        p = tuple(r['p'])
        for lam, mu, op in cells:
            k = (p, str(lam), str(mu), int(op))
            if k not in done:
                tasks.append((p, lam, mu, op))
    print('done_cells=%d todo=%d' % (len(done), len(tasks)), flush=True)
    errf = a.out + '.errors.jsonl'
    t0 = time.time(); nrec = 0; nerr = 0
    with open(a.out, 'a') as fo, open(donef, 'a') as fd:
        if a.procs <= 1:
            it = map(do_cell, tasks); pool = None
        else:
            pool = Pool(a.procs); it = pool.imap_unordered(do_cell, tasks, chunksize=1)
        for k, (p, lam, mu, op, rec, err) in enumerate(it, 1):
            if err is not None:
                nerr += 1
                with open(errf, 'a') as fe:
                    fe.write(json.dumps({'p': list(p), 'lam': str(lam), 'mu': str(mu),
                                         'op': int(op), 'err': err}) + '\n')
                print('ERR', sum(p), [(i+1, x) for i, x in enumerate(p) if x][:4], lam, mu, op, err, flush=True)
            else:
                fo.write(json.dumps(rec, separators=(',', ':')) + '\n'); fo.flush()
                fd.write(json.dumps([list(p), str(lam), str(mu), int(op)]) + '\n'); fd.flush()
                nrec += 1
            if k % a.progress == 0:
                print('  cells %d/%d recs=%d err=%d elapsed=%.1f' %
                      (k, len(tasks), nrec, nerr, time.time() - t0), flush=True)
        if pool is not None:
            pool.close(); pool.join()
    print('CELLS_DONE total_tasks=%d recs=%d err=%d elapsed=%.1f' %
          (len(tasks), nrec, nerr, time.time() - t0), flush=True)

if __name__ == '__main__':
    main()

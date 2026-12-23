#!/usr/bin/env python3
"""Checkpointed free-relaxation exact dual generator for q=28 residual list.

Only tries the cell-free relaxation (exact basis first, then float oracle +
exact rounding/repair).  Profiles whose free relaxation fails are written to
a hard list for cell-wise certification.  Every accepted record is verified
exactly on ALL N variables (int/Fraction only) before being written.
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

def verify_free_allN(model, y, D):
    rows = model['rows']; N = model['N']; c = model['c']
    acc = [0] * N; dobj = 0; seen = set()
    for ri, num in y:
        if ri in seen or ri < 0 or ri >= len(rows):
            raise AssertionError(('bad row', ri))
        seen.add(ri)
        if num > 0:
            raise AssertionError(('positive dual', ri, num))
        if num:
            d, ub = rows[ri]
            dobj += num * ub
            for k, a in d.items():
                acc[k] += num * a
    for k in range(N):
        if acc[k] > D * c[k]:
            raise AssertionError(('infeasible', k, acc[k], D * c[k]))
    return F(model['const']) + F(dobj, D)

def verify_cell_allN(model, y):
    rows = model['rows']; N = model['N']; c = model['c']
    acc = [F(0)] * N; dobj = F(0); seen = set()
    for ri, num, den in y:
        if ri in seen or ri < 0 or ri >= len(rows):
            raise AssertionError(('bad row', ri))
        seen.add(ri)
        if den <= 0:
            raise AssertionError(('bad den', ri, den))
        yi = F(num, den)
        if yi > 0:
            raise AssertionError(('positive dual', ri, num, den))
        d, ub = rows[ri]
        dobj += yi * F(ub)
        for k, a in d.items():
            acc[k] += yi * F(a)
    for k in range(N):
        if acc[k] > c[k]:
            raise AssertionError(('infeasible', k, acc[k], c[k]))
    return model['const'] + dobj

G.verify_free_dual = verify_free_allN
G.verify_cell_dual = verify_cell_allN
G.free_LB = lambda model, y, D, q, n: verify_free_allN(model, y, D) + MF.Phi(q, n) - MF.Bfun(q, n)

def work(task):
    q, n, p = task
    try:
        shift = MF.Phi(q, n) - MF.Bfun(q, n)
        target = F(-1) - shift
        cache = MF.profile_cache(p, q)
        model = MF.build_free(p, q, cache=cache)
        rec = None
        if all(x >= 0 for x in model['c']):
            LB = F(model['const']) + shift
            if LB > -1:
                rec = dict(q=q, n=n, p=list(p), mode='free', D=1, y=[],
                           lb=[int(LB.numerator), int(LB.denominator)])
        if rec is None:
            rec = Q.exact_free_dual(model, target, q, n)
        if rec is None:
            # float oracle + exact rounding
            val, marg = G.solve_float_rows(model['rows'], model['c'], model['const'])
            if val is not None:
                res = G.try_free_dual(model, marg, target, q, n)
                if res is not None:
                    D, y, lb = res
                    rec = dict(q=q, n=n, p=list(p), mode='free', D=int(D), y=y,
                               lb=[int(lb.numerator), int(lb.denominator)])
        if rec is None:
            rec = Q.dual_repair_free(model, target)
        if rec is not None:
            lb0 = verify_free_allN(model, rec['y'], rec['D'])
            LB = lb0 + shift
            if not (LB > -1) or F(rec['lb'][0], rec['lb'][1]) != LB:
                rec = None
        return task, rec
    except Exception:
        return task, None

def read_done(path):
    done = set()
    if os.path.exists(path):
        data = open(path, 'rb').read()
        if data and not data.endswith(b'\n'):
            data = data[:data.rfind(b'\n') + 1]
            open(path, 'wb').write(data)
        for line in data.decode().splitlines():
            if line.strip():
                done.add(tuple(json.loads(line)))
    return done

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--list', default=os.path.join(HERE, 'q28_residual_after_margin.jsonl'))
    ap.add_argument('--out', default=os.path.join(HERE, 'certs/q28_free.jsonl'))
    ap.add_argument('--hard', default=os.path.join(HERE, 'hard_profiles.jsonl'))
    ap.add_argument('--procs', type=int, default=2)
    ap.add_argument('--progress', type=int, default=50)
    a = ap.parse_args()
    os.makedirs(os.path.dirname(os.path.abspath(a.out)), exist_ok=True)
    tasks = []
    for line in open(a.list):
        r = json.loads(line)
        tasks.append((28, r['n'], tuple(r['p'])))
    assert len(set(tasks)) == len(tasks)
    donef = a.out + '.done'
    doneset = read_done(donef)
    # drop partial records not in done
    if os.path.exists(a.out):
        data = open(a.out, 'rb').read()
        if data and not data.endswith(b'\n'):
            data = data[:data.rfind(b'\n') + 1]
        keep = []
        for line in data.decode().splitlines():
            if line.strip():
                rr = json.loads(line)
                if tuple(rr['p']) in doneset:
                    keep.append(line)
        with open(a.out, 'w') as f:
            for line in keep:
                f.write(line + '\n')
    # hard file: keep only failed profiles not in done
    hard = []
    if os.path.exists(a.hard):
        for line in open(a.hard):
            if line.strip():
                r = json.loads(line)
                if tuple(r['p']) not in doneset:
                    hard.append(r)
    hardset = {tuple(r['p']) for r in hard}
    todo = [t for t in tasks if t[2] not in doneset]
    print('free pass tasks=%d done=%d todo=%d procs=%d' % (len(tasks), len(doneset), len(todo), a.procs), flush=True)
    t0 = time.time(); nok = 0; nhard = 0
    with open(a.out, 'a') as fo, open(donef, 'a') as fd, open(a.hard, 'a') as fh:
        if a.procs <= 1:
            it = map(work, todo)
            pool = None
        else:
            pool = Pool(a.procs)
            it = pool.imap_unordered(work, todo, chunksize=1)
        for k, (task, rec) in enumerate(it, 1):
            qq, n, p = task
            if rec is None:
                if p not in hardset:
                    hardset.add(p)
                    fh.write(json.dumps({'q': qq, 'n': n, 'p': list(p)}) + '\n'); fh.flush()
                nhard += 1
            else:
                assert rec['mode'] == 'free'
                fo.write(json.dumps(rec, separators=(',', ':')) + '\n'); fo.flush()
                fd.write(json.dumps(list(p)) + '\n'); fd.flush()
                nok += 1
            if k % a.progress == 0:
                print('  free %d/%d ok=%d hard=%d elapsed=%.1f' % (k, len(todo), nok, nhard, time.time() - t0), flush=True)
        if pool is not None:
            pool.close(); pool.join()
    print('FREE_PASS_DONE total=%d done_before=%d ok=%d hard=%d elapsed=%.1f' %
          (len(tasks), len(doneset), nok, nhard, time.time() - t0), flush=True)

if __name__ == '__main__':
    main()

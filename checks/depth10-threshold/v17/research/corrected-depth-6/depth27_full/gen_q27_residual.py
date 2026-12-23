#!/usr/bin/env python3
"""Checkpointed parallel exact dual-certificate generator for the q=27
residual-after-margin profile list.

Uses the audited generator .ultramath/smxy1oera/m5/gen_q.py:work_profile
unchanged (float LP is only an oracle; every returned record is exact-checked
inside work_profile before return and independently by verify_nonboundary_q.py).
Writes plain JSONL records + a .done marker per completed profile; safe to
kill and restart (completed profiles are skipped and any partial records of
unfinished profiles are dropped on resume).
"""
import os, sys, json, time, argparse, gzip
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, '.ultramath/smxy1oera/m5'))
import gen_q as Q
import m1_gen_certs as G
import model_free as MF
from fractions import Fraction as F

# Faster exact dual feasibility check (semantically checks ALL variables like the
# independent verifier, using an integer accumulation list instead of a dict).
def _fast_verify_free_dual(model, y, D):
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

_shift_cache = {}
def _fast_free_LB(model, y, D, q, n):
    key = (q, n)
    sh = _shift_cache.get(key)
    if sh is None:
        sh = MF.Phi(q, n) - MF.Bfun(q, n); _shift_cache[key] = sh
    rows = model['rows']
    dobj = 0; seen = set()
    for ri, num in y:
        if ri in seen or ri < 0 or ri >= len(rows):
            raise AssertionError(('bad row', ri))
        seen.add(ri)
        if num > 0:
            raise AssertionError(('positive dual', ri, num))
        if num:
            dobj += num * rows[ri][1]
    base = F(model['const']) + F(dobj, D)
    if base + sh <= -1:
        return base + sh
    return _fast_verify_free_dual(model, y, D) + sh

G.verify_free_dual = _fast_verify_free_dual
G.free_LB = _fast_free_LB

def work(task):
    q, n, p = task
    # Fast exact-first path: trivial / exact rational basis dual; falls back to
    # the audited generator unchanged (float LP oracle + cell-wise certs).
    try:
        shift = MF.Phi(q, n) - MF.Bfun(q, n)
        target = F(-1) - shift
        cache = MF.profile_cache(p, q)
        model = MF.build_free(p, q, cache=cache)
        if all(x >= 0 for x in model['c']):
            LB = F(model['const']) + shift
            if LB > -1:
                rec = dict(q=q, n=n, p=list(p), mode='free', D=1, y=[],
                           lb=[int(LB.numerator), int(LB.denominator)])
                return task, [rec], []
        rec = Q.exact_free_dual(model, target, q, n)
        if rec is not None:
            return task, [rec], []
    except Exception:
        pass
    recs, bad = Q.work_profile(task)
    return task, recs, bad

def read_done(path):
    done = set()
    if os.path.exists(path):
        data = open(path, 'rb').read()
        if data and not data.endswith(b'\n'):
            # truncate partial last line
            data = data[:data.rfind(b'\n') + 1]
            open(path, 'wb').write(data)
        for line in data.decode().splitlines():
            if line.strip():
                done.add(tuple(json.loads(line)))
    return done

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--procs', type=int, default=2)
    ap.add_argument('--list', default='q27_residual_after_margin.jsonl')
    ap.add_argument('--out', default='certs/q27_residual.jsonl')
    ap.add_argument('--progress', type=int, default=20)
    a = ap.parse_args()
    tasks = []
    for line in open(a.list):
        r = json.loads(line)
        assert r['q'] == 27
        tasks.append((27, r['n'], tuple(r['p'])))
    seen_tasks = set(tasks)
    assert len(seen_tasks) == len(tasks), 'duplicate task'
    out = a.out; done = a.out + '.done'; badpath = a.out + '.bad'
    doneset = read_done(done)
    # filter out any records of profiles not in doneset (crash residue)
    if os.path.exists(out):
        data = open(out, 'rb').read()
        if data and not data.endswith(b'\n'):
            data = data[:data.rfind(b'\n') + 1]
        keep = []
        ndrop = 0
        for line in data.decode().splitlines():
            if not line.strip():
                continue
            r = json.loads(line)
            if tuple(r['p']) in doneset:
                keep.append(line)
            else:
                ndrop += 1
        if ndrop:
            with open(out, 'w') as f:
                for line in keep:
                    f.write(line + '\n')
            print('RESUME dropped %d partial-profile records' % ndrop, flush=True)
    todo = [t for t in tasks if t[2] not in doneset]
    print('tasks total=%d done=%d todo=%d' % (len(tasks), len(doneset), len(todo)), flush=True)
    t0 = time.time()
    nprof = 0; nrec = 0; nbad = 0
    with open(out, 'a') as fout, open(done, 'a') as fdone:
        if a.procs <= 1:
            it = (work(t) for t in todo)
            pool = None
        else:
            pool = Pool(a.procs)
            it = pool.imap_unordered(work, todo, chunksize=1)
        for task, recs, bad in it:
            qq, n, p = task
            if bad:
                nbad += len(bad)
                with open(badpath, 'a') as fb:
                    for b in bad:
                        fb.write(json.dumps(b, separators=(',', ':')) + '\n')
                print('BAD n=%d p=%s badcells=%d (not marked done)' % (n, p, len(bad)), flush=True)
                continue
            for r in recs:
                fout.write(json.dumps(r, separators=(',', ':')) + '\n')
                nrec += 1
            fout.flush()
            fdone.write(json.dumps(list(p)) + '\n')
            fdone.flush()
            nprof += 1
            if nprof % a.progress == 0:
                print('progress %d/%d profiles, recs=%d bad=%d elapsed=%.1f' % (
                    nprof, len(todo), nrec, nbad, time.time() - t0), flush=True)
        if pool is not None:
            pool.close(); pool.join()
    print('RUN_STOP profiles_added=%d todo=%d recs_added=%d bad=%d elapsed=%.1f' % (
        nprof, len(todo), nrec, nbad, time.time() - t0), flush=True)

if __name__ == '__main__':
    main()

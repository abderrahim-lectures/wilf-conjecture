#!/usr/bin/env python3
"""Free-dual generator for the 320 open n=14 depth-28 residual profiles.

Reuses the audited smxy1oera/m5 generator helpers (float LP oracle only;
every emitted record is exact-checked in int/Fraction before writing).
Checkpointed per profile; hard profiles (free relaxation too weak) are
written to a separate list for cellwise/augmented follow-up.
"""
import os, sys, json, time, argparse
from fractions import Fraction as F
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, '.ultramath/smxy1oera/m5'))
import gen_q as Q
import m1_gen_certs as G
import model_free as MF


def one(task):
    q, n, p = task
    t0 = time.time()
    try:
        shift = F(MF.Phi(q, n) - MF.Bfun(q, n))
        target = F(-1) - shift
        model = MF.build_free(p, q, cache=MF.profile_cache(p, q))
        if all(x >= 0 for x in model['c']):
            LB = F(model['const']) + shift
            if LB > -1:
                rec = dict(q=q, n=n, p=list(p), mode='free', D=1, y=[],
                           lb=[int(LB.numerator), int(LB.denominator)])
                return task, 'easy', rec, None, time.time() - t0
        val, marg = G.solve_float_rows(model['rows'], model['c'], model['const'])
        if val is None:
            return task, 'inf', None, None, time.time() - t0
        margin = val - float(target)
        if val > float(target):
            res = G.try_free_dual(model, marg, target, q, n)
            if res is not None:
                D, y, lb = res
                rec = dict(q=q, n=n, p=list(p), mode='free', D=int(D), y=y,
                           lb=[int(lb.numerator), int(lb.denominator)])
                return task, 'easy', rec, margin, time.time() - t0
            rec = Q.exact_free_dual(model, target, q, n)
            if rec is not None:
                return task, 'exact', rec, margin, time.time() - t0
            rec = Q.dual_repair_free(model, target)
            if rec is not None:
                return task, 'repair', rec, margin, time.time() - t0
            return task, 'exactfail', None, margin, time.time() - t0
        return task, 'hard', None, margin, time.time() - t0
    except Exception as e:
        return task, 'erro', None, repr(e), time.time() - t0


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
    ap.add_argument('--procs', type=int, default=2)
    ap.add_argument('--n', type=int, default=14)
    ap.add_argument('--open-json', default=os.path.join(HERE, '..', '..',
                    '..', 'research', 'corrected-depth-6', 'depth28',
                    'q28_open_residual_v2.json'))
    ap.add_argument('--out', default=os.path.join(HERE, 'certs', 'q28_n14_free.jsonl'))
    ap.add_argument('--progress', type=int, default=10)
    a = ap.parse_args()
    progs = json.load(open(a.open_json))
    tasks = [(28, sum(p), tuple(p)) for p in progs if sum(p) == a.n]
    assert len(tasks) == len(set((t[2] for t in tasks)))
    print('n=%d open profiles=%d' % (a.n, len(tasks)), flush=True)
    out = a.out
    donef = out + '.done'
    hardp = out.replace('.jsonl', '_hard.jsonl')
    doneset = read_done(donef)
    # drop partial records of profiles not in done
    if os.path.exists(out):
        data = open(out, 'rb').read()
        if data and not data.endswith(b'\n'):
            data = data[:data.rfind(b'\n') + 1]
        keep = []
        drop = 0
        for line in data.decode().splitlines():
            if not line.strip():
                continue
            r = json.loads(line)
            if tuple(r['p']) in doneset:
                keep.append(line)
            else:
                drop += 1
        if drop:
            open(out, 'w').write('\n'.join(keep) + ('\n' if keep else ''))
            print('resume dropped partial records', drop, flush=True)
    todo = [t for t in tasks if t[2] not in doneset]
    print('done=%d todo=%d' % (len(doneset), len(todo)), flush=True)
    t0 = time.time()
    counts = {}
    nrec = 0
    with open(out, 'a') as fo, open(donef, 'a') as fd, open(hardp, 'a') as fh:
        if a.procs <= 1:
            it = (one(t) for t in todo)
            pool = None
        else:
            pool = Pool(a.procs)
            it = pool.imap_unordered(one, todo, chunksize=1)
        for i, (task, kind, rec, info, dt) in enumerate(it, 1):
            counts[kind] = counts.get(kind, 0) + 1
            q, n, p = task
            if rec is not None:
                fo.write(json.dumps(rec, separators=(',', ':')) + '\n')
                fo.flush()
                fd.write(json.dumps(list(p)) + '\n')
                fd.flush()
                nrec += 1
            else:
                fh.write(json.dumps(dict(q=q, n=n, p=list(p), kind=kind,
                                         info=str(info), dt=round(dt, 2))) + '\n')
                fh.flush()
            if i % a.progress == 0:
                print('progress %d/%d counts=%s recs=%d elapsed=%.1f' % (
                    i, len(todo), counts, nrec, time.time() - t0), flush=True)
        if pool is not None:
            pool.close()
            pool.join()
    print('DONE counts=%s recs=%d elapsed=%.1f' % (counts, nrec, time.time() - t0), flush=True)


if __name__ == '__main__':
    main()

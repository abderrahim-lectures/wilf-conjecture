#!/usr/bin/env python3
"""Same as gen_q28_residual.py but uses the audited Q.work_profile order:
float oracle + rational rounding first, then exact basis, dual repair, cells.
Checkpointed parallel generator; exact verification inside Q.work_profile and
by verify_depth28_par.py."""
import os, sys, json, time, argparse
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, '.ultamath/nonexistent'))
sys.path.insert(0, os.path.join(ROOT, '.ultramath/smxy1oera/m5'))
import gen_q as Q

def work(task):
    q, n, p = task
    recs, bad = Q.work_profile(task)
    return task, recs, bad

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
    ap.add_argument('--procs', type=int, default=8)
    ap.add_argument('--list', required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--progress', type=int, default=50)
    a = ap.parse_args()
    tasks = []
    for line in open(a.list):
        r = json.loads(line)
        assert r['q'] == 28
        tasks.append((28, r['n'], tuple(r['p'])))
    assert len(set(t[2] for t in tasks)) == len(tasks)
    out = a.out; done = a.out + '.done'; badpath = a.out + '.bad'
    doneset = read_done(done)
    if os.path.exists(out):
        data = open(out, 'rb').read()
        if data and not data.endswith(b'\n'):
            data = data[:data.rfind(b'\n') + 1]
        keep = []; ndrop = 0
        for line in data.decode().splitlines():
            if not line.strip(): continue
            r = json.loads(line)
            if tuple(r['p']) in doneset: keep.append(line)
            else: ndrop += 1
        if ndrop:
            open(out, 'w').write('\n'.join(keep) + '\n')
            print('RESUME dropped', ndrop, flush=True)
    todo = [t for t in tasks if t[2] not in doneset]
    print('tasks total=%d done=%d todo=%d' % (len(tasks), len(doneset), len(todo)), flush=True)
    t0 = time.time(); nprof = 0; nrec = 0; nbad = 0
    with open(out, 'a') as fout, open(done, 'a') as fdone:
        pool = Pool(a.procs) if a.procs > 1 else None
        it = pool.imap_unordered(work, todo, chunksize=1) if pool else (work(t) for t in todo)
        for task, recs, bad in it:
            qq, n, p = task
            if bad:
                nbad += len(bad)
                with open(badpath, 'a') as fb:
                    for b in bad: fb.write(json.dumps(b, separators=(',', ':')) + '\n')
                print('BAD n=%s p=%s badcells=%d' % (n, p[:8], len(bad)), flush=True)
                continue
            for r in recs:
                fout.write(json.dumps(r, separators=(',', ':')) + '\n'); nrec += 1
            fout.flush(); fdone.write(json.dumps(list(p)) + '\n'); fdone.flush()
            nprof += 1
            if nprof % a.progress == 0:
                print('progress %d/%d profiles, recs=%d bad=%d elapsed=%.1f' % (
                    nprof, len(todo), nrec, nbad, time.time() - t0), flush=True)
        if pool: pool.close(); pool.join()
    print('DONE profiles_added=%d todo=%d recs_added=%d bad=%d elapsed=%.1f' % (
        nprof, len(todo), nrec, nbad, time.time() - t0), flush=True)

if __name__ == '__main__':
    main()

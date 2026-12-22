#!/usr/bin/env python3
"""Chunked exact dual-certificate generator (depth q residual+boundary profiles).

Wraps the audited generator `.ultramath/smxy1oera/m5/gen_q.py` (same task
construction and same `work_profile`), but processes one explicit slice
(n, index range) at a time, appends records to a plain JSONL file, flushes per
profile, and records completed profiles in `<out>.done` so a killed run can be
resumed.  Every accepted record is exact-verified inside `work_profile`
(int/Fraction); floating point is used only inside LP oracles.
"""
import os, sys, json, time, argparse

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
M5 = os.path.join(REPO, '.ultramath/smxy1oera/m5')
sys.path.insert(0, M5)
sys.dont_write_bytecode = True
import gen_q as Q

TABLE = os.path.join(REPO, '.ultramath/smxxp7k8a/m6/out/cap_table.json')


def tasks_by_n(q):
    tasks, meta = Q.tasks_for_q(q, TABLE)
    d = {}
    for t in tasks:
        d.setdefault(t[1], []).append(t)
    return d, meta


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--q', type=int, required=True)
    ap.add_argument('--n', type=int, required=True)
    ap.add_argument('--lo', type=int, default=0)
    ap.add_argument('--hi', type=int, default=0)
    ap.add_argument('--out', required=True)
    ap.add_argument('--bad', default=None)
    ap.add_argument('--progress', type=int, default=25)
    a = ap.parse_args()
    q, n = a.q, a.n
    d, meta = tasks_by_n(q)
    tasks = d.get(n, [])
    hi = a.hi if a.hi else len(tasks)
    tasks = tasks[a.lo:hi]
    os.makedirs(os.path.dirname(os.path.abspath(a.out)), exist_ok=True)
    done = set()
    if os.path.exists(a.out + '.done'):
        with open(a.out + '.done') as f:
            for line in f:
                if line.strip():
                    done.add(tuple(json.loads(line)))
    badpath = a.bad or (a.out + '.bad')
    t0 = time.time()
    nrec = 0
    with open(a.out, 'a') as fout, open(a.out + '.done', 'a') as fdone:
        fout.flush()
        for i, task in enumerate(tasks):
            qq, nn, p = task
            if tuple(p) in done:
                continue
            recs, bad = Q.work_profile(task)
            for r in recs:
                fout.write(json.dumps(r, separators=(',', ':')) + '\n')
                nrec += 1
            fout.flush()
            if bad:
                with open(badpath, 'a') as fb:
                    for b in bad:
                        fb.write(json.dumps(b, separators=(',', ':')) + '\n')
            fdone.write(json.dumps(list(p)) + '\n')
            fdone.flush()
            if (i + 1) % a.progress == 0 or i + 1 == len(tasks):
                print('q=%d n=%d %d/%d done recs=%d bad=%d elapsed=%.1f'
                      % (q, n, i + 1, len(tasks), nrec, len(bad), time.time() - t0), flush=True)
    print('SLICE_COMPLETE q=%d n=%d lo=%d hi=%d elapsed=%.1f' % (q, n, a.lo, hi, time.time() - t0), flush=True)


if __name__ == '__main__':
    main()

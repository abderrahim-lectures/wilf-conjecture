#!/usr/bin/env python3
"""Run cadical on an explicit list of (q,L,lam,m,T,rho) Kunz-CNF tasks."""
import json, os, sys, time
from collections import Counter
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run_cnf as R

HERE = os.path.dirname(os.path.abspath(__file__))
CERT = os.path.join(os.path.dirname(HERE), 'certs')

def main():
    infile = sys.argv[1] if len(sys.argv) > 1 else os.path.join(CERT, 'tasks_C42_44_needed.jsonl')
    outfile = sys.argv[2] if len(sys.argv) > 2 else os.path.join(CERT, 'kunz_C42_44_needed.jsonl')
    procs = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    tasks = []
    with open(infile) as fh:
        for line in fh:
            if line.strip():
                t = json.loads(line)
                tasks.append((t['q'], t['L'], tuple(t['lam']), t['m'], t['T'], t['rho'], 180))
    done = set()
    if os.path.exists(outfile):
        for line in open(outfile):
            if line.strip():
                r = json.loads(line)
                done.add((r['q'], r['L'], tuple(r['lam']), r['m'], r['T'], r['rho']))
    todo = [t for t in tasks if (t[0], t[1], t[2], t[3], t[4], t[5]) not in done]
    print('tasks=%d done=%d todo=%d' % (len(tasks), len(done), len(todo)), flush=True)
    t0 = time.time(); status = Counter()
    with Pool(procs) as pool, open(outfile, 'a') as out:
        for i, rec in enumerate(pool.imap_unordered(R.one_task, todo, chunksize=1), 1):
            status[rec['status']] += 1
            out.write(json.dumps(rec) + '\n')
            if rec['status'] not in ('unsat', 'empty'):
                out.flush(); print('NON_UNSAT', rec, flush=True)
            if i % 50 == 0 or i == len(todo):
                out.flush(); print('progress %d/%d %.1fs %s' % (i, len(todo), time.time()-t0, dict(status)), flush=True)
    print('DONE status=%s elapsed=%.1fs' % (dict(status), time.time()-t0))
    bad = [k for k in status if k not in ('unsat', 'empty')]
    sys.exit(0 if not bad else 1)

if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Exact global level-closure sweep for Delta=44 B/K/A-surviving hits.

For each hit whose certificate status contains at least one R call, build the
exact global level-closure CNF (same necessary relaxation as accepted m1
filter, self-contained in lib/closure_global.py), solve with cadical195, and
save canonical CNF SHA-256.  Resume-safe JSONL certificate.

All arithmetic exact; time fields are integer nanoseconds (process_time_ns /
monotonic_ns), never floating point.
"""
import os, sys, json, time, hashlib, argparse
from concurrent.futures import ProcessPoolExecutor

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'lib'))
import closure_global as cg


def work_one(r):
    h = dict(m=r['m'], lam={int(k): v for k, v in r['lam'].items()},
             h=r['h'], alpha_q=r['alpha_q'])
    m = r['m']
    lm = cg.hit_lm(h)
    t0 = time.process_time_ns()
    cnf = cg.build_global(m, lm)
    if cnf is None:
        return dict(idx=r['idx'], m=m, status='E', nv=0, nc=0,
                    cnf_sha256=None, cpu_ns=time.process_time_ns() - t0)
    from pysat.solvers import Solver
    with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
        sat = s.solve()
    if sat:
        sha = None
    else:
        text = cg.canonical_cnf_text(cnf)
        sha = hashlib.sha256(text.encode()).hexdigest()
    return dict(idx=r['idx'], m=m, status=('S' if sat else 'U'),
                nv=cnf.nv, nc=len(cnf.clauses), cnf_sha256=sha,
                cpu_ns=time.process_time_ns() - t0)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--workers', type=int, default=1)
    ap.add_argument('--limit', type=int, default=0)
    args = ap.parse_args()
    cert = os.path.join(HERE, 'certs/delta44_presat.jsonl')
    recs = [json.loads(l) for l in open(cert) if l.strip()]
    surv = [r for r in recs if 'R' in r['status']]
    out = os.path.join(HERE, 'certs/delta44_global_closure.jsonl')
    done = {}
    if os.path.exists(out):
        for line in open(out):
            if line.strip():
                r = json.loads(line)
                done[r['idx']] = r
    todo = [r for r in surv if r['idx'] not in done]
    if args.limit:
        todo = todo[:args.limit]
    print('R-surviving hits', len(surv), 'done', len(done), 'todo', len(todo),
          'workers', args.workers, flush=True)
    t_wall = time.monotonic_ns()
    t_cpu = 0
    with open(out, 'a') as fout:
        if args.workers <= 1:
            it = map(work_one, todo)
            ex = None
        else:
            ex = ProcessPoolExecutor(max_workers=args.workers)
            it = ex.map(work_one, todo, chunksize=32)
        try:
            for k, r in enumerate(it):
                fout.write(json.dumps(r, sort_keys=True) + '\n')
                fout.flush()
                t_cpu += r['cpu_ns']
                if (k + 1) % 250 == 0:
                    wms = (time.monotonic_ns() - t_wall) // 1000000
                    cms = t_cpu // 1000000
                    print(f'  {k+1}/{len(todo)} wall_ms={wms} cpu_ms={cms}',
                          flush=True)
        finally:
            if ex is not None:
                ex.shutdown()
    wms = (time.monotonic_ns() - t_wall) // 1000000
    print(f'done batch={len(todo)} wall_ms={wms} cpu_ms={t_cpu//1000000}',
          flush=True)


if __name__ == '__main__':
    main()

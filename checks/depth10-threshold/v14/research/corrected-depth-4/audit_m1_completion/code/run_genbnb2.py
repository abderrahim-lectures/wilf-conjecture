#!/usr/bin/env python3
"""Run gen_bnb (exact q=4 branch-and-bound) on every residual (lam,m) pair of a
given layer (q,L), in parallel, storing one result JSON per job in certs/runs/.
Resumable.  Exact integers only."""
import os, sys, json, subprocess, re, time, concurrent.futures
HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
BIN = os.path.join(HERE, 'gen_bnb2')
RUNDIR = os.path.join(PKG, 'certs', 'runs2')
RE = re.compile(r"Q=(\d+) D=(\d+) LL=(\d+) M=(\d+) a3=(\d+) a2=(\d+) a1=(\d+) "
                r"nodes=(\d+) leaves=(\d+) neg=(\d+) minW=(-?\d+)")

def jobkey(r):
    lam = r['lam']; return (r['m'], lam.count(3), lam.count(2), lam.count(1))

def run_job(args):
    M, a3, a2, a1, q, D, L, tmo = args
    out = os.path.join(RUNDIR, f"{q}_{D}_{L}_{M}_{a3}_{a2}_{a1}.out")
    if os.path.exists(out):
        return (args, 'cached', open(out).read().strip().splitlines()[-1])
    try:
        p = subprocess.run([BIN, str(q), str(D), str(L), str(M), str(a3), str(a2), str(a1)],
                           capture_output=True, text=True, timeout=tmo)
    except subprocess.TimeoutExpired:
        return (args, 'timeout', None)
    if p.returncode != 0:
        return (args, 'nonzero', (p.returncode, p.stdout[-300:], p.stderr[-300:]))
    line = None
    for ln in p.stdout.strip().splitlines():
        if RE.search(ln):
            line = ln
    if not line:
        return (args, 'badout', p.stdout[-300:])
    with open(out, 'w') as f:
        f.write(line + "\n")
    return (args, 'done', line)

def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('scanfile')   # scan_layer output with RESIDUAL lines
    ap.add_argument('--q', type=int, default=4)
    ap.add_argument('--L', type=int, default=21)
    ap.add_argument('--timeout', type=int, default=30)
    ap.add_argument('--budget', type=int, default=600)
    ap.add_argument('--procs', type=int, default=4)
    a = ap.parse_args()
    os.makedirs(RUNDIR, exist_ok=True)
    res = [json.loads(l[9:]) for l in open(a.scanfile) if l.startswith('RESIDUAL ')]
    import glob
    done1 = set()
    for f in glob.glob(os.path.join(PKG, 'certs', 'runs', '*.out')):
        parts = os.path.basename(f).split('.')[0].split('_')
        done1.add(tuple(int(x) for x in parts[3:7]))
    jobs = {}
    for r in res:
        M, a3, a2, a1 = jobkey(r)
        if (M, a3, a2, a1) in done1:
            continue
        jobs[(M, a3, a2, a1)] = None
    D = a.L - a.q
    tasks = [(M, a3, a2, a1, a.q, D, a.L, a.timeout) for (M, a3, a2, a1) in jobs]
    t0 = time.time()
    nc = nd = nt = no = 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.procs) as ex:
        futs = {}
        it = iter(tasks)
        pending = set()
        for _ in range(a.procs):
            try:
                t = next(it); pending.add(ex.submit(run_job, t))
            except StopIteration:
                break
        while pending:
            done, pending = concurrent.futures.wait(pending, return_when=concurrent.futures.FIRST_COMPLETED)
            for f in done:
                t, st, line = f.result()
                if st == 'cached': nc += 1
                elif st == 'done': nd += 1
                elif st == 'timeout': nt += 1
                else: no += 1; print('PROBLEM', t, st, line, flush=True)
                try:
                    t2 = next(it); pending.add(ex.submit(run_job, t2))
                except StopIteration:
                    pass
            if time.time() - t0 > a.budget:
                print('BUDGET exhausted; pending futures will be abandoned', flush=True)
                break
    print(f"cached={nc} done={nd} timeout={nt} other={no} elapsed={time.time()-t0:.1f}s", flush=True)
    outs = [f for f in os.listdir(RUNDIR) if f.endswith('.out')]
    print('total result files:', len(outs), 'of', len(jobs), 'jobs', flush=True)

if __name__ == '__main__':
    main()

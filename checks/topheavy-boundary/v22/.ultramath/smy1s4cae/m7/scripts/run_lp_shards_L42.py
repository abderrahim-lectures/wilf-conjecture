#!/usr/bin/env python3
"""Deterministic resumable driver for coarse LP Farkas certificate shards.

For each shard s in 0..nsh-1:
  input  cells/q6_L42/shard_q6_L42_s.txt
  output cells/q6_L42/farkas_q6_L42_s.jsonl.gz
         cells/q6_L42/survkeys_q6_L42_s.jsonl
         cells/q6_L42/gen_farkas_s.log
         cells/q6_L42/farkas_q6_L42_s.done
A shard with its .done marker is skipped.  Partial outputs of an interrupted
shard are overwritten on the next attempt.  At most `--jobs` generators run
concurrently (default 2, one thread each).  Stops starting new shards once
`--budget` seconds have elapsed so the shell call can exit cleanly.
"""
import argparse, os, subprocess, sys, time

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--root', default=os.path.abspath(os.path.join(os.path.dirname(__file__), '..')))
    ap.add_argument('--nsh', type=int, default=32)
    ap.add_argument('--jobs', type=int, default=2)
    ap.add_argument('--budget', type=float, default=2400.0)
    ap.add_argument('--max-start', type=int, default=0)
    args = ap.parse_args()
    root = args.root
    cell = os.path.join(root, 'cells', 'q6_L42')
    script = os.path.join(root, 'scripts', 'gen_farkas.py')
    env = os.environ.copy()
    env.update(OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', MKL_NUM_THREADS='1')
    t0 = time.time()
    running = []  # (s, proc, logf, t_start)
    started_total = 0
    next_s = 0
    def done(s):
        return os.path.exists(os.path.join(cell, f'farkas_q6_L42_s{s}.done'))
    def launch(s):
        inp = os.path.join(cell, f'shard_q6_L42_{s}.txt')
        cert = os.path.join(cell, f'farkas_q6_L42_s{s}.jsonl.gz')
        surv = os.path.join(cell, f'survkeys_q6_L42_s{s}.jsonl')
        logp = os.path.join(cell, f'gen_farkas_s{s}.log')
        logf = open(logp, 'w')
        p = subprocess.Popen([sys.executable, script, inp, '6', cert, surv],
                             stdout=logf, stderr=subprocess.STDOUT, env=env)
        return (s, p, logf, time.time())
    def finish(item):
        s, p, logf, ts = item
        rc = p.wait()
        logf.close()
        if rc == 0:
            with open(os.path.join(cell, f'farkas_q6_L42_s{s}.done'), 'w') as f:
                f.write('DONE\n')
            print(f'S{ s:02d} OK wall={time.time()-ts:.1f}s', flush=True)
            return True
        print(f'S{ s:02d} FAIL rc={rc} wall={time.time()-ts:.1f}s', flush=True)
        return False
    # advance past done shards; keep queue semantics
    pending = [s for s in range(args.nsh) if not done(s)]
    print(f'pending shards={len(pending)} of {args.nsh}', flush=True)
    idx = 0
    fail = 0
    while idx < len(pending) or running:
        # launch up to jobs if budget and max-start allow
        while (idx < len(pending) and len(running) < args.jobs
               and (args.max_start == 0 or started_total < args.max_start)
               and time.time() - t0 < args.budget):
            s = pending[idx]; idx += 1
            # if output leftovers exist, remove (will be overwritten)
            for suf in [f'farkas_q6_L42_s{s}.jsonl.gz', f'survkeys_q6_L42_s{s}.jsonl']:
                pth = os.path.join(cell, suf)
                if os.path.exists(pth):
                    os.remove(pth)
            print(f'S{ s:02d} START', flush=True)
            running.append(launch(s))
            started_total += 1
        if not running:
            break
        # wait for any completion
        while True:
            for it in running:
                if it[1].poll() is not None:
                    running.remove(it)
                    if not finish(it): fail += 1
                    break
            else:
                time.sleep(1.0)
                continue
            break
    print(f'DRIVER_DONE started={started_total} pending_left={len([s for s in range(args.nsh) if not done(s)])} fail={fail} wall={time.time()-t0:.1f}', flush=True)
    return 1 if fail else 0

if __name__ == '__main__':
    sys.exit(main())

#!/usr/bin/env python3
"""Re-run all full-alpha exact CAD computations needed for the
non-concentrated Farey exception proofs, with at most 3 concurrent jobs.
This is the slow part of the reproduction (~tens of minutes)."""
import os, subprocess, sys, time
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(HERE)
jobs = [
    ['scripts/run_cad_full_support12.py', '7', '1'],
    ['scripts/run_cad_full_support12.py', '7', '2'],
    ['scripts/run_cad_full_support12.py', '8', '1'],
    ['scripts/run_cad_full_support12.py', '8', '2'],
    ['scripts/run_cad_full_n3.py', '8', '2', '3', '0'],
    ['scripts/run_cad_full_n3.py', '9', '1', '2', '0'],
    ['scripts/run_cad_full_n3.py', '9', '2', '2', '1'],
    ['scripts/run_cad_full_n3.py', '9', '1', '3', '0'],
    ['scripts/run_cad_full_n3.py', '9', '2', '3', '0'],
    ['scripts/run_cad_full_n3.py', '10', '1', '2', '0'],
    ['scripts/run_cad_full_n3.py', '10', '2', '2', '1'],
    ['scripts/run_cad_full_n3.py', '10', '1', '3', '0'],
    ['scripts/run_cad_full_n3.py', '10', '2', '3', '0'],
    ['scripts/run_cad_full_n3.py', '11', '1', '2', '0'],
    ['scripts/run_cad_full_n3.py', '11', '2', '2', '1'],
    ['scripts/run_cad_full_n3.py', '11', '1', '3', '0'],
    ['scripts/run_cad_full_n3.py', '11', '2', '3', '0'],
    ['scripts/run_cad_full_n3.py', '11', '2', '4', '0'],
    ['scripts/run_cad_full_n3.py', '11', '3', '3', '1'],
    ['scripts/run_cad_full_n3.py', '12', '1', '3', '0'],
    ['scripts/run_cad_full_n3.py', '12', '2', '3', '0'],
    ['scripts/run_cad_full_n3.py', '12', '2', '4', '0'],
    ['scripts/run_cad_full_n3.py', '12', '3', '3', '1'],
]
os.makedirs('logs', exist_ok=True)
MAXP = 3
running = []
queue = list(jobs)
t0 = time.time()
failed = []
while queue or running:
    while queue and len(running) < MAXP:
        cmd = queue.pop(0)
        name = '_'.join(x.replace('/', '_') for x in cmd[1:]) or 'job'
        fn = os.path.join('logs', 'rerun_' + '_'.join(cmd[1:]) + '.log')
        f = open(fn, 'w')
        p = subprocess.Popen(['python3'] + cmd, stdout=f, stderr=subprocess.STDOUT)
        running.append((p, cmd, f, fn))
        print('START', cmd, flush=True)
    time.sleep(2)
    still = []
    for p, cmd, f, fn in running:
        rc = p.poll()
        if rc is None:
            still.append((p, cmd, f, fn))
        else:
            f.close()
            print('DONE', cmd, 'rc=', rc, 'elapsed=', round(time.time()-t0, 1), flush=True)
            if rc != 0:
                failed.append((cmd, fn))
    running = still
if failed:
    print('FAILURES:', failed)
    sys.exit(1)
print('ALL FULL CAD RERUNS SUCCEEDED in', round(time.time()-t0, 1), 's')

#!/usr/bin/env python3
"""Generate the 44 residual profiles at q=17,n=9 supported in levels 1..3
(p_4=0), non-concentrated, missing from the first run of gen_new_profiles.py."""
import os, sys, json, gzip, time
from multiprocessing import Pool
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
REPO = os.path.abspath(os.path.join(HERE, '../../../..'))
sys.path.insert(0, os.path.join(REPO, 'research/homology-resolutions-3'))
sys.path.insert(0, os.path.join(REPO, 'research/corrected-q1112'))
sys.path.insert(0, os.path.join(REPO, 'research/corrected-general-q10/q11_q12'))
import m1_gen_certs as G

def comps(total, length, p1min):
    if length == 1:
        yield (total,)
        return
    if p1min:
        for p1 in range(1, total + 1):
            for tail in comps(total - p1, length - 1, False):
                yield (p1,) + tail
    else:
        for v in range(total + 1):
            for tail in comps(total - v, length - 1, False):
                yield (v,) + tail

q, n = 17, 9
tasks = []
for c in comps(n, 3, True):
    if c[0] == n:
        continue
    p = tuple(c) + (0,) * (q - 2 - 3)
    tasks.append((q, n, p))
print('tasks', len(tasks), flush=True)
out = os.path.join(ROOT, 'certs', 'new_q17_extra.jsonl.gz')
t0 = time.time(); nrec = 0; badall = []; modes = {'free': 0, 'cell': 0}
with gzip.open(out, 'wt') as fout, Pool(3) as pool:
    for recs, bad in pool.imap(G.work_profile, tasks, chunksize=1):
        badall.extend(bad)
        for r in recs:
            fout.write(json.dumps(r, separators=(',', ':')) + '\n')
            nrec += 1; modes[r['mode']] += 1
print('DONE records', nrec, 'modes', modes, 'bad', len(badall), 'time %.1f' % (time.time() - t0), flush=True)

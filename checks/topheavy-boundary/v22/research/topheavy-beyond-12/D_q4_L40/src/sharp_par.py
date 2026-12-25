#!/usr/bin/env python3
"""Parallel driver for sharp_filter_cell.py: splits LP-survivor rows into
W chunks, runs the unmodified generator per chunk in its own directory, and
merges exact certificates/feasible rows back into canonical input order."""
import gzip, hashlib, json, os, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
DATA = os.path.join(ROOT, 'data')
WORK = os.path.join(ROOT, 'work', 'sharp_parts')

def full_key_fields(alpha, p, aq, m, rho):
    return (tuple(alpha), tuple(p), aq, m, rho)

def row_full_key(t):
    # q=4 row: L,a1,a2,a3,p2,p3,n,D,delta,aq,pq,m,e,rho,0,0
    a = tuple(t[1:4]); p = (a[0] + 1, t[4], t[5]); aq = t[9]; m = t[11]; rho = t[13]
    return (a, p, aq, m, rho)

def main():
    W = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    infile = os.path.join(DATA, 'q4_L40_lp_surv.txt')
    rows = [ln.rstrip('\n') for ln in open(infile) if ln.strip()]
    os.makedirs(WORK, exist_ok=True)
    # clean old
    for fn in os.listdir(DATA):
        if fn.startswith('q4_L40_s') and ('sharp' in fn):
            os.remove(os.path.join(DATA, fn))
    procs = []
    t0 = time.time()
    for i in range(W):
        inp = os.path.join(WORK, f'in_{i:02d}.txt')
        with open(inp, 'w') as f:
            for ln in rows[i::W]:
                f.write(ln + '\n')
        log = open(os.path.join(WORK, f'w{i:02d}.log'), 'w')
        cmd = [sys.executable, os.path.join(HERE, 'sharp_filter_cell.py'), '4', inp, f'q4_L40_s{i}']
        procs.append((subprocess.Popen(cmd, stdout=log, stderr=subprocess.STDOUT), log, i))
    bad = 0
    for p, log, i in procs:
        rc = p.wait(); log.close()
        if rc != 0: bad += 1; print('worker fail', i, rc)
    if bad: raise SystemExit(1)
    cert = {}; feas = {}
    nc = nf = 0
    for i in range(W):
        cpath = os.path.join(DATA, f'q4_L40_s{i}_sharp_farkas.jsonl.gz')
        fpath = os.path.join(DATA, f'q4_L40_s{i}_sharp_feasible.txt')
        with gzip.open(cpath, 'rt') as f:
            for ln in f:
                if not ln.strip(): continue
                r = json.loads(ln)
                k = full_key_fields(r['alpha'], r['p'], r['aq'], r['m'], r['rho'])
                assert k not in cert; cert[k] = ln.rstrip('\n'); nc += 1
        for ln in open(fpath):
            if not ln.strip(): continue
            t = tuple(int(x) for x in ln.split())
            k = row_full_key(t)
            assert k not in feas; feas[k] = ' '.join(map(str, t)); nf += 1
    assert not (set(cert) & set(feas))
    assert len(cert) + len(feas) == len(rows), (len(cert), len(feas), len(rows))
    tmpf = os.path.join(DATA, 'q4_L40_sharp_feasible.txt.tmp')
    tmpc = os.path.join(DATA, 'q4_L40_sharp_farkas.jsonl.gz.tmp')
    with open(tmpf, 'w') as ff, gzip.open(tmpc, 'wt') as fc:
        for ln in rows:
            t = tuple(int(x) for x in ln.split())
            k = row_full_key(t)
            if k in feas:
                ff.write(feas[k] + '\n')
            elif k in cert:
                fc.write(cert[k] + '\n')
            else:
                raise SystemExit('missing key')
    os.replace(tmpf, os.path.join(DATA, 'q4_L40_sharp_feasible.txt'))
    os.replace(tmpc, os.path.join(DATA, 'q4_L40_sharp_farkas.jsonl.gz'))
    import re
    for fn in os.listdir(DATA):
        if re.match(r'^q4_L40_s\d+_sharp', fn):
            os.remove(os.path.join(DATA, fn))
    def sha(p):
        h = hashlib.sha256(); h.update(open(p, 'rb').read()); return h.hexdigest()
    print(f'SHARP_PAR_DONE rows={len(rows)} feasible={nf} certified={nc} fails=0 time={time.time()-t0:.1f}s')
    print('sharp_feasible_sha256', sha(os.path.join(DATA, 'q4_L40_sharp_feasible.txt')))
    print('sharp_farkas_sha256', sha(os.path.join(DATA, 'q4_L40_sharp_farkas.jsonl.gz')))
    return 0

if __name__ == '__main__':
    sys.exit(main())

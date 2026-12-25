#!/usr/bin/env python3
"""Parallel exact verification of saved LP, sharpened-window and width
Farkas certificates using the independent reference verifiers."""
import gzip, json, os, sys, time, multiprocessing as mp
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE); DATA = os.path.join(ROOT, 'data')
sys.path.insert(0, HERE)
import verify_farkas_ref as vfr
import verify_sharp_ref as vsr

def full_key_row(t):
    a=tuple(t[1:4]); p=(a[0]+1,t[4],t[5]); return (a,p,t[9],t[11],t[13])

_ORIG = None
def init_sharp(orig): 
    global _ORIG; _ORIG = orig

def check_lp_chunk(lines):
    bad=[]; n=0
    for ln in lines:
        if not ln.strip(): continue
        rec=json.loads(ln); n+=1
        ok,info=vfr.verify_cert(rec)
        if not ok:
            bad.append((rec.get('alpha'),rec.get('p'),rec.get('aq'),str(info)))
            if len(bad)>5: break
    return n,bad

def check_sharp_chunk(lines):
    bad=[]; n=0
    for ln in lines:
        if not ln.strip(): continue
        rec=json.loads(ln); n+=1
        ok,info=vsr.verify_cert(rec,_ORIG)
        if not ok:
            bad.append((rec.get('alpha'),rec.get('p'),rec.get('aq'),str(info)))
            if len(bad)>5: break
    return n,bad

def run_parallel(fn, lines, nworkers, initializer=None, initargs=()):
    chunks=[lines[i:i+1000] for i in range(0,len(lines),1000)]
    if nworkers<=1:
        if initializer: initializer(*initargs)
        res=[fn(c) for c in chunks]
    else:
        with mp.Pool(nworkers, initializer=initializer, initargs=initargs) as pool:
            res=pool.map(fn, chunks)
    n=sum(r[0] for r in res); bad=[]
    for r in res: bad.extend(r[1])
    return n,bad

def main():
    nworkers=int(sys.argv[1]) if len(sys.argv)>1 else 6
    t0=time.time()
    print('loading lp certs...', flush=True)
    lp_lines=list(gzip.open(os.path.join(DATA,'q4_L40_farkas.jsonl.gz'),'rt'))
    print(f'loaded {len(lp_lines)} lines', flush=True)
    n,bad=run_parallel(check_lp_chunk, lp_lines, nworkers)
    print(f'LP_CERTS checked={n} bad={len(bad)} time={time.time()-t0:.1f}s', flush=True)
    if bad: print(bad[:5]); return 1
    del lp_lines
    sharp_orig={full_key_row(tuple(map(int,ln.split()))) for ln in open(os.path.join(DATA,'q4_L40_lp_surv.txt')) if ln.strip()}
    sharp_lines=list(gzip.open(os.path.join(DATA,'q4_L40_sharp_farkas.jsonl.gz'),'rt'))
    t1=time.time()
    n,bad=run_parallel(check_sharp_chunk, sharp_lines, nworkers, init_sharp, (sharp_orig,))
    print(f'SHARP_CERTS checked={n} bad={len(bad)} time={time.time()-t1:.1f}s', flush=True)
    if bad: print(bad[:5]); return 1
    del sharp_lines
    width_orig={full_key_row(tuple(map(int,ln.split()))) for ln in open(os.path.join(DATA,'q4_L40_sharp_feasible.txt')) if ln.strip()}
    width_lines=list(gzip.open(os.path.join(DATA,'q4_L40_width_farkas.jsonl.gz'),'rt'))
    t2=time.time()
    n,bad=run_parallel(check_sharp_chunk, width_lines, nworkers, init_sharp, (width_orig,))
    print(f'WIDTH_CERTS checked={n} bad={len(bad)} time={time.time()-t2:.1f}s', flush=True)
    if bad: print(bad[:5]); return 1
    print(f'VERIFY_CERTS_ALL_PASSED total_time={time.time()-t0:.1f}s', flush=True)
    return 0
if __name__=='__main__':
    sys.exit(main())

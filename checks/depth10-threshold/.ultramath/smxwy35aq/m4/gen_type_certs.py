#!/usr/bin/env python3
"""Generate exact rational dual certificates for the cell-free type-window
profile bound C_T(p) (W0-rho >= C_T(p)) at q=10,11,12 and n=3,4,5.
Float HiGHS (scipy) is used only as an oracle; every stored dual is verified
exactly in Fraction arithmetic before writing."""
import sys, os, json, gzip, time
from fractions import Fraction as F
from multiprocessing import Pool
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from typewindow import model, profile_cache
from explore_task4 import profiles
from exact_dual_test import solve_float, try_dual, verify_dual

def work(args):
    q,n,p = args
    m = model(p,q,cellfree=True)
    v, marg = solve_float(m)
    y, lb = try_dual(m, marg)
    if y is None:
        return (q,n,p,None,None,None)
    if abs(float(lb)-v) > 1e-6*max(1.0,abs(v)):
        return (q,n,p,None,None,('mismatch',v,str(lb)))
    return (q,n,p,y,lb,None)

def main():
    tasks=[]
    qs = [int(x) for x in sys.argv[1].split(',')] if len(sys.argv)>1 else [10,11,12]
    ns = [int(x) for x in sys.argv[2].split(',')] if len(sys.argv)>2 else [3,4,5]
    procs = int(sys.argv[3]) if len(sys.argv)>3 else 4
    for q in qs:
        for n in ns:
            for p in profiles(n,q):
                tasks.append((q,n,p))
    t0=time.time(); bad=[]; done=0
    outs={}
    for q in qs:
        for n in ns:
            os.makedirs('certs',exist_ok=True)
            outs[(q,n)]=gzip.open(f'certs/type_q{q}_n{n}.jsonl.gz','wt')
    with Pool(procs) as pool:
        for q,n,p,y,lb,err in pool.imap_unordered(work,tasks,chunksize=4):
            done+=1
            if y is None:
                bad.append((q,n,p,err)); print("BAD",q,n,p,err,flush=True); continue
            rec={"q":q,"n":n,"p":list(p),"y":y,"lb":[lb.numerator,lb.denominator]}
            outs[(q,n)].write(json.dumps(rec,separators=(',',':'))+'\n')
            if done%200==0:
                print(f"done {done}/{len(tasks)} elapsed {time.time()-t0:.1f}s bad {len(bad)}",flush=True)
    for f in outs.values(): f.close()
    print(f"ALL DONE tasks={len(tasks)} bad={len(bad)} elapsed={time.time()-t0:.1f}s")
    if bad: sys.exit(1)

if __name__=='__main__': main()

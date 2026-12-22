#!/usr/bin/env python3
"""Generate exact dual certificates (free or cell-wise) for:
  - residual profiles supported in levels <= Jmin-1 (non-concentrated),
    for each (q,n) with Jmin > 2 in out/cap_table.json;
  - support-{1,2}, p2>=1 boundary profiles at n in {q-1,q}.
Uses research/homology-resolutions-3/m1_gen_certs.py read-only as LP oracle
and exact self-checker; outputs records to certs/new_q{q}.jsonl.gz.
Run with PYTHONDONTWRITEBYTECODE=1.
"""
import os, sys, json, gzip, time, argparse
from math import comb
from multiprocessing import Pool

HERE=os.path.dirname(os.path.abspath(__file__))
ROOT=os.path.dirname(HERE)
# repo root is three levels up from .ultramath/<swarm>/<member>
REPO=os.path.abspath(os.path.join(HERE,'../../../..'))
sys.path.insert(0, os.path.join(REPO,'research/homology-resolutions-3'))
sys.path.insert(0, os.path.join(REPO,'research/corrected-q1112'))
sys.path.insert(0, os.path.join(REPO,'research/corrected-general-q10/q11_q12'))
import m1_gen_certs as G

SKIP_RESIDUAL={17:{3,4,5,6,8}}  # m1 already certifies all profiles at these n

def compositions_fixed_length(total, length, prefix_min1=True):
    """Yield tuples (p1,...,p_length) of nonnegative ints summing total with p1>=1."""
    if length == 1:
        yield (total,)
        return
    if not prefix_min1:
        for v in range(total+1):
            for tail in compositions_fixed_length(total-v, length-1, False):
                yield (v,)+tail
        return
    for p1 in range(1,total+1):
        for rest in compositions_fixed_length(total-p1, length-1, False):
            yield (p1,)+rest

def residual_profiles(q,n,J):
    L=J-1
    for comp in compositions_fixed_length(n,L,True):
        if comp[0]==n:  # concentrated, covered separately
            continue
        yield tuple(comp)+(0,)*(q-2-L)

def boundary12_profiles(q,n):
    for p2 in range(1,n):
        yield (n-p2,p2)+(0,)*(q-4)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--qlo',type=int,default=17)
    ap.add_argument('--qhi',type=int,default=26)
    ap.add_argument('--procs',type=int,default=3)
    ap.add_argument('--only-q',type=int,default=0)
    a=ap.parse_args()
    T=json.load(open(os.path.join(ROOT,'out','cap_table.json')))
    t0=time.time()
    qs=[a.only_q] if a.only_q else list(range(a.qlo,a.qhi+1))
    for q in qs:
        tasks=[]
        for n in range(3,q-1):
            ent=T.get(str(q),{}).get(str(n))
            if not ent or not ent.get('Jmin'): continue
            J=ent['Jmin']
            if J<=2: continue
            if n in SKIP_RESIDUAL.get(q,set()): continue
            cnt=0
            for p in residual_profiles(q,n,J):
                tasks.append((q,n,p)); cnt+=1
            print('q=%d n=%d J=%d residual profiles=%d'%(q,n,J,cnt),flush=True)
        for n in (q-1,q):
            cnt=0
            for p in boundary12_profiles(q,n):
                tasks.append((q,n,p)); cnt+=1
            print('q=%d n=%d boundary12 profiles=%d'%(q,n,cnt),flush=True)
        print('q=%d TOTAL tasks=%d'%(q,len(tasks)),flush=True)
        out=os.path.join(ROOT,'certs','new_q%d.jsonl.gz'%q)
        nrec=0; badall=[]; done=0; modes={'free':0,'cell':0}
        with gzip.open(out,'wt') as fout, Pool(a.procs) as pool:
            for recs,bad in pool.imap(G.work_profile,tasks,chunksize=1):
                done+=1; badall.extend(bad)
                for r in recs:
                    fout.write(json.dumps(r,separators=(',',':'))+'\n'); nrec+=1
                    modes[r['mode']]+=1
                if done%200==0 or done==len(tasks):
                    print('  q=%d done %d/%d recs %d modes %s bad %d elapsed %.1f'%(q,done,len(tasks),nrec,modes,len(badall),time.time()-t0),flush=True)
        if badall:
            json.dump(badall,open(os.path.join(ROOT,'out','bad_q%d.json'%q),'w'))
            print('WARNING bad profiles q=%d: %d'%(q,len(badall)),flush=True)
        print('DONE q=%d records=%d modes=%s bad=%d elapsed=%.1f'%(q,nrec,modes,len(badall),time.time()-t0),flush=True)

if __name__=='__main__':
    main()

#!/usr/bin/env python3
"""Float LP scan of base relaxation for target W0-B_q(n)-cLp, given q and profile list."""
import sys, os, json, time
from math import comb
from fractions import Fraction as F
from multiprocessing import Pool
REPO=os.path.abspath(os.path.join(os.path.dirname(__file__),'..','..','..','..'))
sys.path.insert(0,os.path.join(REPO,'research/closest-key-lemmas'))
import qmodel_ref as qm
import lp_probe

def profiles_n(n,q):
    # p_1..p_{q-2} sum n, p_1>=1, p_{q-1}=0
    parts=q-3
    def rec(i,rem):
        if i==parts:
            yield (rem,); return
        for v in range(rem+1):
            for t in rec(i+1,rem-v): yield (v,)+t
    for p1 in range(1,n+1):
        for rest in rec(1,n-p1):
            yield (p1,)+rest

def work(args):
    q,p,target,cLp,cells=args
    vals=lp_probe.eval_profile(q,p,target,cLp,cells)
    vals=[v for v in vals if v[0] is not None]
    mn=min(vals) if vals else None
    return p,mn,vals

def main():
    q=int(sys.argv[1]); n=int(sys.argv[2]); target=sys.argv[3] if len(sys.argv)>3 else 'B'
    cLp=float(sys.argv[4]) if len(sys.argv)>4 else 0.0
    ncpu=int(sys.argv[5]) if len(sys.argv)>5 else 4
    cells=qm.cell_list(q)
    ps=list(profiles_n(n,q))
    tasks=[(q,p,target,cLp,cells) for p in ps]
    t0=time.time(); best=None; bad=[]; allmin=[]
    with Pool(ncpu) as pool:
        for i,(p,mn,vals) in enumerate(pool.imap_unordered(work,tasks,chunksize=1)):
            allmin.append((mn,p))
            if best is None or (mn and mn[0]<best[0]): best=(mn[0],mn[1],p)
            if mn and mn[0] <= -1: bad.append((mn[0],p,mn[1],str(mn[2]),str(mn[3]),mn[4]))
            if (i+1)%20==0: print(f'{i+1}/{len(tasks)} elapsed {time.time()-t0:.0f}s best {best}',flush=True)
    allmin.sort()
    print('DONE q',q,'n',n,'target',target,'cLp',cLp,'profiles',len(ps),'time',time.time()-t0)
    print('worst 15:',allmin[:15])
    print('bad<=-1 count',len(bad),bad[:20])

if __name__=='__main__': main()

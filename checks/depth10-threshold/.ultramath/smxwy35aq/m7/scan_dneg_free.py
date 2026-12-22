#!/usr/bin/env python3
import sys,json,time,argparse
from multiprocessing import Pool
sys.path.insert(0,'.')
from aggmodel import build_agg, solve_float, Bfun, Phi

def one(item):
    D,p,cq,cqm1=item
    q=Q; n=sum(p)
    m=build_agg(p,q,free=True)
    v,marg=solve_float(m)
    return D,v,p,m['N'],len(m['rows'])

def init(q):
    global Q; Q=q

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('q',type=int); ap.add_argument('inp'); ap.add_argument('--procs',type=int,default=4)
    a=ap.parse_args()
    items=json.load(open(a.inp))
    t0=time.time(); bad=[]; good=0; mn=(1e99,None)
    with Pool(a.procs,initializer=init,initargs=(a.q,)) as pool:
        for D,v,p,N,R in pool.imap_unordered(one,items,chunksize=8):
            if v is None or v<=-1:
                bad.append((v,p,D,N,R))
                if len(bad)<=20: print('BAD',bad[-1],flush=True)
            else:
                good+=1
                if v<mn[0]: mn=(v,p)
    print('q',a.q,'items',len(items),'good',good,'bad',len(bad),'min_good',mn,'time %.1f'%(time.time()-t0))
    bad.sort(key=lambda x:x[0] if x[0] is not None else 1e99)
    for b in bad: print('BADLIST',b)
if __name__=='__main__': main()

#!/usr/bin/env python3
import sys, time, random, argparse, json, gzip
from multiprocessing import Pool
sys.path.insert(0,'.')
from aggmodel import build_agg, solve_float, Bfun, Phi

def profiles_p0(n,q):
    # p_1..p_{q-2} sum n, p_1>=1
    def rec(level,rem):
        if level==q-2:
            yield (rem,); return
        for v in range(rem+1):
            for tail in rec(level+1,rem-v): yield (v,)+tail
    for p1 in range(1,n+1):
        for rest in rec(2,n-p1): yield (p1,)+rest+(0,)

def one(p):
    q=Q; n=sum(p)
    m=build_agg(p,q,free=True)
    v,marg=solve_float(m)
    return v,p,m['N'],len(m['rows'])

def init(q): 
    global Q; Q=q

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('q',type=int); ap.add_argument('n',type=int); ap.add_argument('--limit',type=int,default=0)
    ap.add_argument('--procs',type=int,default=4); ap.add_argument('--out',default=None)
    a=ap.parse_args()
    profs=list(profiles_p0(a.n,a.q))
    if a.limit: profs=profs[:a.limit]
    t0=time.time(); bad=[]; mn=(1e99,None); cnt=0; maxN=0
    with Pool(a.procs,initializer=init,initargs=(a.q,)) as pool:
        for v,p,N,R in pool.imap_unordered(one,profs,chunksize=32):
            cnt+=1
            if v is not None and v<mn[0]: mn=(v,p,N,R)
            if v is None or v<=-1:
                bad.append((v,p,N,R))
                if len(bad)<=10: print('BAD',bad[-1],flush=True)
            if cnt%2000==0:
                print(f'cnt {cnt}/{len(profs)} bad {len(bad)} mn {mn} elapsed {time.time()-t0:.1f}',flush=True)
    print(f'q={a.q} n={a.n} profiles {cnt} bad {len(bad)} min {mn} time {time.time()-t0:.1f}')
    if a.out:
        with gzip.open(a.out,'wt') as f:
            for v,p,N,R in bad: f.write(json.dumps([v,list(p),N,R])+'\n')
if __name__=='__main__': main()

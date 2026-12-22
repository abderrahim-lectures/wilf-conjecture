#!/usr/bin/env python3
import sys,json,time,argparse
from multiprocessing import Pool
sys.path.insert(0,'.')
from aggmodel import build_agg, solve_float, Bfun, Phi
from scan_free import profiles_p0
from fractions import Fraction as F

def cell_list(q):
    from math import gcd
    pts=sorted(set(F(a,b) for b in range(1,q) for a in range(b+1)))
    out=[]
    for i in range(len(pts)-1):
        a,b=pts[i],pts[i+1]
        out.append((a,a,False)); out.append((a,b,True))
    return out

def one(args):
    q,p=args
    n=sum(p)
    shift=Phi(q,n)-Bfun(q,n)
    target=F(-1)-shift
    cells=cell_list(q)
    mn=None; arg=None; bad=[]
    for lam,mu,op in cells:
        m=build_agg(p,q,lam,mu,op)
        v,_=solve_float(m)
        lbB=v+float(shift) if v is not None else None
        if lbB is None or lbB<=-1:
            bad.append((str(lam),str(mu),op,v,float(shift)))
        if mn is None or (lbB is not None and lbB<mn):
            mn=lbB; arg=(str(lam),str(mu),op)
    return p,mn,arg,bad

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('q',type=int); ap.add_argument('inp'); ap.add_argument('--procs',type=int,default=4)
    a=ap.parse_args()
    items=json.load(open(a.inp))
    profs=[]
    for D,p,cq,cqm1 in items:
        p=tuple(p)
        # non-concentrated only
        if any(x>0 for x in p[1:]): profs.append((a.q,p))
    t0=time.time(); allbad=0; mn=(1e99,None)
    with Pool(a.procs) as pool:
        for p,v,arg,bad in pool.imap_unordered(one,profs,chunksize=2):
            allbad+=len(bad)
            if v is not None and v<mn[0]: mn=(v,p,arg)
            if bad:
                print('CELLBAD',p,bad[:5],flush=True)
    print('q',a.q,'profiles',len(profs),'cellbad',allbad,'min',mn,'time %.1f'%(time.time()-t0))
if __name__=='__main__': main()

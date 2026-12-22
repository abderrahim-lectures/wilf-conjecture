#!/usr/bin/env python3
"""Generate exact rational dual certificates for q=11,12 residual profiles.

Output:
  free_q{q}.jsonl.gz : one cell-free aggregated-model dual per profile
  cell_q{q}.jsonl.gz : Farey-cell duals (all cells) for profiles where the
                       cell-free relaxation does not reach the target.
All duals stored by row signature; exact Fraction verification on generation.
"""
import sys, os, json, gzip, time, argparse
from fractions import Fraction as F
from multiprocessing import Pool
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,HERE)
from certlib import (build_model, solve_float, rationalize, exact_basis_cert,
                     to_signature, Phi, Bfun, cell_list)

def shift(q,n): return Phi(q,n)-Bfun(q,n)

def needs_list(q, path):
    items=json.load(open(path))
    out=[]
    for D,p,cq,cqm1 in items:
        n=sum(p); sh=shift(q,n)
        if D < -sh and any(x>0 for x in p[1:-1]):
            out.append(tuple(p))
    return out

def get_cert(model, target):
    v,marg=solve_float(model)
    y,lb=rationalize(model,marg,target)
    if y is None:
        y,lb=exact_basis_cert(model,target)
    return y,lb

def one_profile(args):
    q,p=args
    p=tuple(p); n=sum(p); sh=shift(q,n); target=F(-1)-sh
    free_rec=None; cell_recs=[]; bad=[]
    # try cell-free
    ok=False
    try:
        m=build_model(p,q,free=True)
        y,lb=get_cert(m,target)
        free_rec={"q":q,"p":list(p),"y":to_signature(m,y),
                  "lb":[int(lb.numerator),int(lb.denominator)]}
        ok=True
    except Exception:
        ok=False
    if not ok:
        for lam,mu,op in cell_list(q):
            try:
                m=build_model(p,q,free=False,lam=lam,mu=mu,is_open=op)
                y,lb=get_cert(m,target)
                cell_recs.append({"q":q,"p":list(p),"lam":str(lam),"mu":str(mu),"op":int(op),
                                  "y":to_signature(m,y),
                                  "lb":[int(lb.numerator),int(lb.denominator)]})
            except Exception as e:
                bad.append((str(lam),str(mu),int(op),str(e)))
                break
    return p,free_rec,cell_recs,bad

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('q',type=int); ap.add_argument('--dneg',required=True)
    ap.add_argument('--outfree',required=True); ap.add_argument('--outcell',required=True)
    ap.add_argument('--bad',default=None); ap.add_argument('--procs',type=int,default=4)
    ap.add_argument('--limit',type=int,default=0)
    a=ap.parse_args()
    profs=needs_list(a.q,a.dneg)
    if a.limit: profs=profs[:a.limit]
    t0=time.time(); nf=0; nc=0; nbad=0; nprof=0; allbad=[]
    with gzip.open(a.outfree,'wt') as ff, gzip.open(a.outcell,'wt') as fc, Pool(a.procs) as pool:
        for p,free_rec,cell_recs,bad in pool.imap_unordered(one_profile,[(a.q,p) for p in profs],chunksize=4):
            nprof+=1
            if free_rec:
                ff.write(json.dumps(free_rec,separators=(',',':'))+'\n'); nf+=1
            else:
                for r in cell_recs:
                    fc.write(json.dumps(r,separators=(',',':'))+'\n'); nc+=1
            if bad:
                allbad.append((list(p),bad)); nbad+=1
                print('BAD',p,bad[:3],flush=True)
            if nprof%200==0 or nprof==len(profs):
                print('q=%d prof %d/%d free %d cellrecs %d badprof %d elapsed %.1f'%(a.q,nprof,len(profs),nf,nc,nbad,time.time()-t0),flush=True)
    print('DONE q=%d profiles=%d free=%d cellrecs=%d badprof=%d time=%.1f'%(a.q,nprof,nf,nc,nbad,time.time()-t0),flush=True)
    if a.bad:
        json.dump(allbad,open(a.bad,'w'))
    if allbad: raise SystemExit(2)
if __name__=='__main__': main()

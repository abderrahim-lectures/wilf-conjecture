#!/usr/bin/env python3
"""Second independent exact verification package for the q=9 depth-nine certificates.
Uses independent_full.py / independent_activity_model.py (no imports from models.py).
"""
import sys, os, json, gzip, time, argparse
from fractions import Fraction as F
from multiprocessing import Pool
from math import gcd
HERE=os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0,HERE)
import independent_full as ind
import independent_activity_model as iam

def fast_dual(m,y):
    N=m['N']; D=1; ys=[]
    for ri,num,den in y:
        num=int(num); den=int(den)
        if num>0: raise AssertionError('positive dual')
        ys.append((int(ri),num,den)); D=D//gcd(D,den)*den
    acc={}; dobj=0
    for ri,num,den in ys:
        Y=num*(D//den); d,ub=m['rows'][ri]
        dobj+=Y*int(ub)
        for k,a in d.items(): acc[k]=acc.get(k,0)+Y*int(a)
    for k in range(N):
        ck=m['c'][k]; cn=ck.numerator; cd=ck.denominator
        if acc.get(k,0)*cd>cn*D: raise AssertionError(('infeasible',k))
    const=m['const']; cn=const.numerator; cd=const.denominator*dobj # placeholder
    cn=const.numerator; cd=const.denominator
    lbn=cn*D+cd*dobj; lbd=cd*D
    if lbn<=-lbd: raise AssertionError('weak')
    return F(lbn,lbd)

def work(args):
    kind,chunk=args; minlb=None; info=None; cnt=0; caches={}
    for rec in chunk:
        p=tuple(rec['p']); lam=F(rec['lam']); mu=F(rec['mu']); op=bool(rec['op'])
        if kind=='base': m=ind.base(p,lam,mu,op,False)
        elif kind=='linear': m=ind.build_linear(p,lam,mu,op)
        elif kind=='moment': m=ind.build_moment(p,lam,mu,op)
        elif kind=='activity': m=iam.build_activity_ind(p[0]-1,p[1],lam,mu,op)
        else: raise ValueError(kind)
        y=rec['y']
        if kind in ('base','linear'): lb=fast_dual(m,y)
        else: lb=ind.verify_dual(m,[(i,int(n),int(d)) for i,n,d in y],F(-1))
        stored=F(int(rec['lb'][0]),int(rec['lb'][1]))
        if lb!=stored: raise AssertionError(('lb mismatch',p,lb,stored))
        cnt+=1
        if minlb is None or lb<minlb: minlb=lb; info=(sum(p),p,str(lam),str(mu),op)
    return cnt,minlb,info

def verify(path,kind,procs):
    t0=time.time(); chunks=[]; buf=[]; nrec=0; keys=set()
    with gzip.open(path,'rt') as f:
        for line in f:
            if not line.strip(): continue
            r=json.loads(line); nrec+=1
            key=(tuple(r['p']),r['lam'],r['mu'],bool(r['op']))
            if key in keys: raise AssertionError(('duplicate',key))
            keys.add(key); buf.append(r)
            if len(buf)>=200: chunks.append(buf); buf=[]
        if buf: chunks.append(buf)
    minlb=None; info=None; cnt=0
    with Pool(procs) as pool:
        for c,ml,inf in pool.imap_unordered(work,((kind,ch) for ch in chunks),chunksize=1):
            cnt+=c
            if ml is not None and (minlb is None or ml<minlb): minlb=ml; info=inf
    print(path,kind,'records',cnt,'min_lower',minlb,float(minlb) if minlb is not None else None,'at',info,'time %.1fs'%(time.time()-t0),flush=True)
    return keys,minlb

if __name__=='__main__':
    ap=argparse.ArgumentParser(); ap.add_argument('--procs',type=int,default=8)
    ap.add_argument('--certs',default=os.path.join(HERE,'certs'))
    a=ap.parse_args()
    kb,lb=verify(os.path.join(a.certs,'base.jsonl.gz'),'base',a.procs)
    ka,la=verify(os.path.join(a.certs,'modelA128.jsonl.gz'),'linear',a.procs)
    km,lm=verify(os.path.join(a.certs,'moment47.jsonl.gz'),'moment',a.procs)
    kx,lx=verify(os.path.join(a.certs,'activity4.jsonl.gz'),'activity',a.procs)
    print('INDEPENDENT ALL OK',len(kb),len(ka),len(km),len(kx),'minlb',lb,la,lm,lx)

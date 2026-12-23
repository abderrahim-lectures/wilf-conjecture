#!/usr/bin/env python3
"""Cell-parallel exact dual generator for the 3 remaining q=27 residual
profiles (2,12,0..),(3,11,0..),(4,10,0..) (n=14, Jmax=2) whose free relaxations
fail. Uses the audited gen_q cell machinery; each cell task is independent and
every returned record is exact-checked before writing. Resume-safe per cell."""
import os, sys, json, time
from fractions import Fraction as F
from math import gcd
from multiprocessing import Pool
HERE=os.path.dirname(os.path.abspath(__file__))
ROOT=os.path.abspath(os.path.join(HERE,'..','..','..'))
sys.dont_write_bytecode=True
sys.path.insert(0, os.path.join(ROOT,'.ultramath/smxy1oera/m5'))
import gen_q as Q
import model_free as MF
import models_Q as MQ
from exact_basis import exact_basis_cert
Q27=27; N14=14
PROFILES=[(2,12,0,0)+(0,)*21, (3,11,0,0)+(0,)*21, (4,10,0,0)+(0,)*21]
assert all(len(p)==25 and sum(p)==14 for p in PROFILES)
_CACHE={}
def init_worker():
    global _CACHE
    for p in PROFILES:
        _CACHE[p]=MQ.profile_cache(p,Q27)
def do_cell(task):
    p,lam,mu,op=task
    shift=MF.Phi(Q27,N14)-MF.Bfun(Q27,N14)
    target=F(-1)-shift
    cm=MQ.base_model(p,lam,mu,op,Q27,cache=_CACHE[p])
    if all(x>=0 for x in cm['c']) and F(cm['const'])+shift>-1:
        LBC=F(cm['const'])+shift
        return dict(q=Q27,n=N14,p=list(p),mode='cell',lam=str(lam),mu=str(mu),op=int(op),y=[],lb=[int(LBC.numerator),int(LBC.denominator)])
    v,mg=MQ.solve_float(cm)
    y=None; lb=None
    if mg is not None:
        res=Q.G.try_cell_dual(cm,mg,target)
        if res is not None: y,lb=res
    if y is None:
        try:
            def _vdual(mo,yy,tg):
                lbv=Q.G.verify_cell_dual(mo,yy)
                if lbv<=tg: raise AssertionError(('bound',lbv,tg))
                return lbv
            y,lb=exact_basis_cert(cm,_vdual,target)
        except Exception:
            y=None
    if y is None:
        res=Q.dual_repair_cell(cm,target)
        if res is not None: y,lb=res
    if y is None:
        return {'ERR':list(p),'lam':str(lam),'mu':str(mu),'op':int(op)}
    lbB=lb+shift
    if not (lbB>-1): return {'ERR':list(p),'lam':str(lam),'mu':str(mu),'op':int(op),'lbB':str(lbB)}
    return dict(q=Q27,n=N14,p=list(p),mode='cell',lam=str(lam),mu=str(mu),op=int(op),y=y,lb=[int(lbB.numerator),int(lbB.denominator)])
def main():
    out=os.path.join(HERE,'certs/q27_extra3.jsonl')
    donef=out+'.done'
    cells=MQ.cell_list(Q27)
    assert len(cells)==424
    done=set()
    if os.path.exists(donef):
        for line in open(donef):
            if line.strip():
                r=json.loads(line); done.add((tuple(r[0]),r[1],r[2],r[3]))
    tasks=[]
    for p in PROFILES:
        for lam,mu,op in cells:
            key=(p,str(lam),str(mu),int(op))
            if key not in done: tasks.append((p,lam,mu,op))
    print('extra3 total cells',len(PROFILES)*len(cells),'todo',len(tasks),flush=True)
    t0=time.time(); nrec=0; nerr=0
    with open(out,'a') as fo, open(donef,'a') as fd:
        with Pool(12,initializer=init_worker) as pool:
            for i,rec in enumerate(pool.imap_unordered(do_cell,tasks,chunksize=1),1):
                if 'ERR' in rec:
                    nerr+=1; print('ERR',rec,flush=True); continue
                fo.write(json.dumps(rec,separators=(',',':'))+'\n'); fo.flush(); nrec+=1
                fd.write(json.dumps([list(rec['p']),rec['lam'],rec['mu'],rec['op']])+'\n'); fd.flush()
                if i%100==0: print('progress',i,'/',len(tasks),'recs',nrec,'err',nerr,'elapsed %.1f'%(time.time()-t0),flush=True)
    print('EXTRA3_DONE recs=%d bad=%d elapsed=%.1f'%(nrec,nerr,time.time()-t0),flush=True)
if __name__=='__main__': main()

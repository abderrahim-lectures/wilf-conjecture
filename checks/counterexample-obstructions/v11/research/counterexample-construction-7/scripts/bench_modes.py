#!/usr/bin/env python3
"""CPU-time benchmark: gated vs plain (reflection only) build+solve, 20 D44 calls."""
import os, sys, json, resource
from collections import Counter
HERE = os.path.dirname(os.path.abspath(__file__)); BASE = os.path.dirname(HERE)
ROOT = os.path.dirname(os.path.dirname(BASE)); CC6 = os.path.join(ROOT,'research','counterexample-construction-6')
sys.path.insert(0, os.path.join(CC6,'lib')); sys.path.insert(0, os.path.join(ROOT,'.ultramath','smxym6ggh','m2'))
import scan_pq1_hits as sph, sat_realise as sr
import engine as eng_pt, engine_opt as eo
from pysat.solvers import Solver
def cpu():
    r=resource.getrusage(resource.RUSAGE_SELF); return r.ru_utime+r.ru_stime
def add_reflection(clauses,X,dom,rstar,m,q=9):
    seen=set()
    for r in range(1,m):
        if r==rstar: continue
        rp=(rstar-r)%m
        if rp==0: continue
        key=(min(r,rp),max(r,rp))
        if key in seen: continue
        seen.add(key); need=q if (r<=rstar and rp<=rstar) else q+1
        for u in dom[r]:
            xu=-X[(r,u)]
            for v in dom[rp]:
                if u+v<need:
                    clauses.append([xu,-X[(rp,v)]] if rp!=r else [xu])
def main():
    cnt,hits=sph.partition_hits(9,44)
    recs=[json.loads(l) for l in open(os.path.join(BASE,'work','rem44_0.jsonl')) if l.strip()]
    sel=recs[::max(1,len(recs)//20)][:20]
    for mode in ('gated','plain'):
        for solver in ('glucose42','kissat404'):
            tb=ts=0.0; nU=0
            for rec in sel:
                idx,rho=rec['idx'],rec['rho']; h=hits[idx]; m=h['m']
                lm=Counter({9-d:mult for d,mult in h['lam'].items()}); lm[9]+=m-1-h['h']
                allocs=[{1:0,2:a[0],3:a[1],4:a[2],5:a[3],6:a[4],7:a[5],8:a[6],9:a[7]} for a in rec['allocs']]
                t0=cpu()
                built=eng_pt.build_cnf_pt(m,9,rho,lm,h['n'],pq=1)
                if built is None: continue
                cnf,X,dom,rstar,eps=built; clauses=list(cnf.clauses); nv=cnf.nv
                add_reflection(clauses,X,dom,rstar,m,9)
                if mode=='gated':
                    sels,nv=eo.add_shared_alloc_gates(clauses,X,lm,rstar,m,allocs,nv)
                tb=cpu()-t0
                t1=cpu()
                with Solver(name=solver,bootstrap_with=clauses) as s: sat=s.solve()
                ts+=cpu()-t1; tb+=0
                if not sat: nU+=1
                else: print('SAT',idx,rho,mode,solver,flush=True)
            print(f'mode={mode} solver={solver} n={len(sel)} U={nU} build_cpu={tb:.3f} solve_cpu={ts:.3f} total={tb+ts:.3f}',flush=True)
if __name__=='__main__': main()

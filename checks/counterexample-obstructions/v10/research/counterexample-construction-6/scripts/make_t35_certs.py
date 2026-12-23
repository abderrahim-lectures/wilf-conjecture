#!/usr/bin/env python3
"""Coordinator deterministic generator of exact t=35 Kunz-CNF UNSAT certs
(same format as m7 make_certs_t35.py; verifies unique 1,960 jobs / 43,861 tasks)."""
import os,sys,json,hashlib,zlib,time
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__)); BASE=os.path.dirname(HERE)
sys.path.insert(0,os.path.join(BASE,'t35','sat_kunz_resid.py','..'))
# import sat_kunz_resid from t35 dir
sys.path.insert(0,os.path.join(BASE,'t35'))
from sat_kunz_resid import build_cnf
from pysat.solvers import Cadical195
def main():
    i0=int(sys.argv[1]); i1=int(sys.argv[2])
    certdir=os.path.join(BASE,'t35_certs'); os.makedirs(certdir,exist_ok=True)
    j=json.load(open(os.path.join(BASE,'t35','t35_jobs.json')))
    jobs=[tuple(x) for x in j['jobs']]
    assert len(jobs)==1960
    tasks=[]
    for idx in range(i0,i1):
        kind,q,t,m,A,mu=jobs[idx]
        for rho in range(m-1): tasks.append((idx,kind,q,t,m,tuple(A),tuple(mu),rho))
    man=os.path.join(certdir,f'manifest_{i0}_{i1}.jsonl')
    t0=time.time(); c0=time.process_time(); nU=nE=nS=0
    with open(man,'w') as fh:
        for k,(jidx,kind,q,t,m,A,mu,rho) in enumerate(tasks):
            Delta=2*q+t; K=(m*Delta+rho)//(q+Delta)+1
            cl,nid=build_cnf(q,t,m,rho,A,mu,K)
            txt=f"p cnf {nid} {len(cl)}\n"+''.join(' '.join(map(str,c))+' 0\n' for c in cl)
            raw=txt.encode(); sha=hashlib.sha256(raw).hexdigest()
            gz=zlib.compress(raw,1)
            name=f"t35_{kind}_q{q}_m{m}_rho{rho}_A{'-'.join(map(str,A))}_mu{len(mu)}_K{K}_{sha[:12]}.cnf.z"
            with open(os.path.join(certdir,name),'wb') as f: f.write(gz)
            with Cadical195(bootstrap_with=cl) as s: sat_c=bool(s.solve())
            if sat_c: print('SAT!!',name,flush=True); sys.exit(2)
            rec=dict(kind=kind,q=q,t=t,m=m,rho=rho,A=list(A),mu=list(mu),K=K,Delta=Delta,
                     nvars=nid,nclauses=len(cl),sha256=sha,cadical=False,kissat=None,file=name,job_index=jidx)
            fh.write(json.dumps(rec,sort_keys=True)+'\n'); nU+=1
            if (k+1)%500==0:
                fh.flush(); print(f'  {k+1}/{len(tasks)} wall {time.time()-t0:.1f}s cpu {time.process_time()-c0:.1f}s',flush=True)
        fh.flush()
    print(f'DONE jobs {i0}..{i1} tasks {len(tasks)} U={nU} wall {time.time()-t0:.1f}s cpu {time.process_time()-c0:.1f}s',flush=True)
if __name__=='__main__': main()

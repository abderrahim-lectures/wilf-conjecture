#!/usr/bin/env python3
"""Exact Kunz-CNF UNSAT certificates for all residual t=30 small-q survivors.
All assertions exact integers; CNF solved by pysat cadical195 and kissat404.
"""
import os, sys, json, hashlib, time
from collections import Counter
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from sat_kunz_resid import build_cnf
from pysat.solvers import Cadical195, Kissat404

# Residual jobs after closure / B_match / parity / K5 kills (computed in
# work/analyze_t30_survivors.py, output logs/analyze_t30_survivors.out).
JOBS = [
 ('K3',41,30,21,(2,2,19),(3,2,2,1,1,1,1,1)),
 ('K3',41,30,24,(2,2,19),(2,2,2,1,1,1,1,1,1)),
 ('K3',41,30,21,(2,2,20),(4,2,2,1,1,1,1,1)),
 ('K3',41,30,21,(2,2,20),(3,2,2,2,1,1,1,1)),
 ('K3',41,30,24,(2,2,20),(3,2,2,1,1,1,1,1,1)),
 ('K3',41,30,27,(2,2,20),(2,2,2,1,1,1,1,1,1,1)),
 ('K3',41,30,24,(2,2,21),(3,2,2,2,1,1,1,1,1)),
 ('K3',42,30,21,(2,2,20),(3,2,2,1,1,1,1,1)),
 ('K3',42,30,24,(2,2,20),(2,2,2,1,1,1,1,1,1)),
 ('K3',42,30,21,(2,2,21),(4,2,2,1,1,1,1,1)),
 ('K3',42,30,24,(2,2,21),(3,2,2,1,1,1,1,1,1)),
 ('K3',42,30,27,(2,2,21),(2,2,2,1,1,1,1,1,1,1)),
 ('K3',43,30,21,(2,2,21),(3,2,2,1,1,1,1,1)),
 ('K3',43,30,24,(2,2,21),(2,2,2,1,1,1,1,1,1)),
 ('K3',44,30,21,(2,2,22),(3,2,2,1,1,1,1,1)),
 ('K4DH',41,30,21,(1,19,20,21),(2,1,1,1,1,1,1,1)),
 ('K4DH',41,30,21,(2,19,20,21),(3,1,1,1,1,1,1,1)),
 ('K4DH',41,30,21,(2,19,20,21),(2,2,1,1,1,1,1,1)),
 ('K4DH',41,30,23,(2,19,20,21),(2,1,1,1,1,1,1,1,1)),
 ('K4DH',43,30,21,(2,20,21,22),(2,1,1,1,1,1,1,1)),
]

def one(task):
    kind,q,t,m,A,mu,rho = task
    Delta=2*q+t
    K=(m*Delta+rho)//(q+Delta)+1
    cl,nid=build_cnf(q,t,m,rho,A,mu,K)
    txt=f"p cnf {nid} {len(cl)}\n" + ''.join(' '.join(map(str,c))+' 0\n' for c in cl)
    certdir=os.path.join(HERE,'certs','t30')
    os.makedirs(certdir,exist_ok=True)
    sha=hashlib.sha256(txt.encode()).hexdigest()
    name=f"t30_{kind}_q{q}_m{m}_rho{rho}_A{'-'.join(map(str,A))}_mu{len(mu)}_K{K}_{sha[:12]}.cnf"
    path=os.path.join(certdir,name)
    open(path,'w').write(txt)
    with Cadical195(bootstrap_with=cl) as s:
        sat_c=s.solve()
    with Kissat404(bootstrap_with=cl) as s:
        sat_k=s.solve()
    return dict(kind=kind,q=q,t=t,m=m,rho=rho,A=A,mu=mu,K=K,Delta=Delta,
                nvars=nid,nclauses=len(cl),sha256=sha,
                cadical=sat_c,kissat=sat_k,file=name)

def main():
    limit=int(sys.argv[1]) if len(sys.argv)>1 else 0
    tasks=[]
    for (kind,q,t,m,A,mu) in JOBS:
        for rho in range(m-1):
            tasks.append((kind,q,t,m,A,mu,rho))
    if limit: tasks=tasks[:limit]
    print(f"solving {len(tasks)} CNF tasks from {len(JOBS)} jobs", flush=True)
    t0=time.time()
    # use 3 workers to share the 4-core VM respectfully
    with Pool(3) as pool:
        recs=[]
        for i,rec in enumerate(pool.imap_unordered(one,tasks,chunksize=1)):
            recs.append(rec)
            if rec.get('cadical') or rec.get('kissat'):
                print("SAT!!",rec,flush=True)
            if (i+1)%50==0:
                print(f"  {i+1}/{len(tasks)} done in {time.time()-t0:.1f}s",flush=True)
    recs.sort(key=lambda r:(r['kind'],r['q'],r['m'],r['rho'],r['A'],r['mu']))
    all_unsat=all((not r['cadical']) and (not r['kissat']) for r in recs)
    print(f"done {len(recs)} tasks in {time.time()-t0:.1f}s; all_unsat={all_unsat}")
    if limit==0:
        with open(os.path.join(HERE,'certs','t30_manifest.jsonl'),'w') as f:
            for r in recs:
                f.write(json.dumps(r,sort_keys=True)+'\n')
    return 0 if all_unsat else 1

if __name__=="__main__":
    sys.exit(main())

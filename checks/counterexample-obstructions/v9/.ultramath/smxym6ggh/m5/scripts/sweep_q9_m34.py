#!/usr/bin/env python3
"""Adversarial exact sweep of all q=9, p_q=1, Delta=41 formal hits with m=34.

For each hit and rho: either the arc-aware pair bound N(rho) < alpha_q kills
(status B), or our fixed-deficit carry-form CNF with W<0 is solved by
cadical195 (status UNSAT/empty/SAT).  No p_q=1 or primitive-count constraint
is used in the CNF, so UNSAT is stronger; any SAT model is a raw-verified
Wilf counterexample.
"""
import sys, os, json, time, hashlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import profile_sat as PS
from q9_hit_sat import q9_raw_verify
from pysat.solvers import Solver
M2=os.path.abspath(os.path.join(os.path.dirname(__file__),'..','..','..','smxy17dm3','m2'))
sys.path.insert(0,M2)
import scan_pq1_hits as sph, pairbound as pb

def cnf_hash(cnf):
    h=hashlib.sha256()
    h.update(f"p cnf {cnf.nv} {len(cnf.clauses)}\n".encode())
    for cl in cnf.clauses:
        h.update((' '.join(map(str,cl))+' 0\n').encode())
    return h.hexdigest()

def main():
    outpath=os.path.abspath(os.path.join(os.path.dirname(__file__),'..','certs','q9_delta41_m34.jsonl'))
    t_start=time.time()
    cnt,hits=sph.partition_hits(9,41)
    cache={}
    for line in open(os.path.join(M2,'bounds_cache_delta41.jsonl')):
        r=json.loads(line); cache[(tuple(r['n']),r['m'])]=r['bounds']
    mtarget=34
    stats=dict(partitions=cnt,hits_total=len(hits),hits_m=0,calls=0,B=0,U=0,E=0,S=0)
    recs=[]
    for idx,h in enumerate(hits):
        if h['m']!=mtarget: continue
        stats['hits_m']+=1
        n=pb.level_counts(h['lam'],h['alpha_q']); nvec=tuple(n[u] for u in range(1,10))
        bounds=cache[(nvec,h['m'])]
        lam=[]
        for d,mult in h['lam'].items(): lam += [int(d)]*mult
        calls=[]
        for rho in range(h['rho'][0], h['rho'][1]+1):
            stats['calls']+=1
            if bounds[rho] < h['alpha_q']:
                calls.append(dict(rho=rho,status='B',bound=bounds[rho]))
                stats['B']+=1
                continue
            t0=time.time()
            built,why=PS.build_profile_cnf(h['m'],9,rho,lam)
            if built is None:
                calls.append(dict(rho=rho,status='empty',why=why))
                stats['E']+=1
                continue
            cnf,X,dom,rstar,eps=built
            sha=cnf_hash(cnf)
            with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
                sat=s.solve(); model=s.get_model() if sat else None
            dt=round(time.time()-t0,4)
            if sat:
                lev=PS.decode_levels(model,X,dom,h['m'])
                res=q9_raw_verify(h['m'],rho,lev)
                assert res['W']<0, ('SAT but W>=0?',res)
                calls.append(dict(rho=rho,status='SAT',nv=cnf.nv,nc=len(cnf.clauses),sha256=sha,witness=res,elapsed=dt))
                stats['S']+=1
                print('COUNTEREXAMPLE!!!',idx,h,rho,res,flush=True)
            else:
                calls.append(dict(rho=rho,status='UNSAT',nv=cnf.nv,nc=len(cnf.clauses),sha256=sha,elapsed=dt))
                stats['U']+=1
        recs.append(dict(idx=idx,m=h['m'],lam=h['lam'],alpha_q=h['alpha_q'],n=h['n'],
                         rho_lo=h['rho'][0],rho_hi=h['rho'][1],calls=calls))
        if stats['hits_m']%100==0:
            print('progress hits',stats['hits_m'],'calls',stats['calls'],'U',stats['U'],'B',stats['B'],'elapsed',round(time.time()-t_start,1),flush=True)
    with open(outpath,'w') as f:
        for r in recs: f.write(json.dumps(r)+'\n')
    print('DONE stats',stats,'elapsed',round(time.time()-t_start,1),flush=True)
    print('saved',outpath)

if __name__=='__main__':
    main()

#!/usr/bin/env python3
"""Exact Kunz-CNF UNSAT certificates for all residual t=32 survivors."""
import os, sys, json, hashlib, time
from collections import Counter
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.dont_write_bytecode=True
from sat_kunz_resid import build_cnf
from m8_verify_helpers import parse_sq, pair_counts_full, bad_m_exact, b_match, parity_kill
from scan_k2dh import _parts_le_tuple
from pysat.solvers import Cadical195, Kissat404

def build_jobs():
    t=32
    summ,surv=parse_sq(os.path.join(HERE,'logs','sq_t32.out'))
    jobs=set(); counts=Counter()
    for r in surv:
        q,A,mu,h=r['q'],r['A'],r['mu'],r['h']
        lam=[q-a for a in A]+list(mu)
        h2,pa2,pp2,pm2,zp2=pair_counts_full(lam,q)
        assert (h2,pa2,pp2,pm2,zp2)==(h,r['pa'],r['pp'],r['pm'],r['zp'])
        bm=bad_m_exact(q,t,h,pa2,pp2,pm2,zp2); Delta=2*q+t
        if r['kind']=='K5_SURV':
            assert bm==[21],(r,bm); counts['K5']+=1; continue
        if r['kind']=='K3_SURV':
            As=sorted(A); A1,A2=As[0],As[1]
            Mrest=max([q-a for a in As[2:]]+list(mu)) if (len(As)>2 or mu) else 0
            assert (q-A1-A2-1>Mrest) and (q-2*A1-1>Mrest)
            bad3=[m for m in bm if m%3==0]
            if not bad3: counts['K3_closure']+=1
            else:
                counts['K3_SAT_jobs']+=len(bad3)
                for m in bad3: jobs.add(('K3',q,t,m,A,mu))
            continue
        for m in bm:
            maxD0=m*Delta//(q+Delta); bmv=b_match(q,lam,h,m)
            if bmv<=maxD0: counts['DH_Bmatch']+=1; continue
            pk=parity_kill(q,A,mu,h,m)
            if pk: counts['DH_parity']+=1; continue
            counts['DH_SAT_jobs']+=1; jobs.add(('DH',q,t,m,A,mu))
    # A1=1 k3df branch
    ncases=nb4=nimp=nclos=0
    for q in range(41,2*t+12):
        maxrest=(q-2)//2
        for A2 in range(1,5):
            for A3 in range(A2,(q+1)//2+1):
                R=t+1+A2+A3-q
                if R<0: continue
                for mu in _parts_le_tuple(R,maxrest):
                    lam=[q-1,q-A2,q-A3]+list(mu)
                    h,pa,pp,pm,zp=pair_counts_full(lam,q)
                    bm=bad_m_exact(q,t,h,pa,pp,pm,zp)
                    ncases+=1
                    if not bm: nb4+=1; continue
                    Mmu=mu[0] if mu else 0; M0=max(q-A3,Mmu); A1=1
                    assert (q-A1-A2-1>M0) and (q-2*A1-1>M0)
                    if A2==2 and Mmu<q-A3-2:
                        nimp+=1; continue
                    bad3=[m for m in bm if m%3==0]
                    if not bad3: nclos+=1; continue
                    for m in bad3:
                        counts['A1_SAT_jobs']+=1
                        jobs.add(('A1',q,t,m,(1,A2,A3),mu))
    stats=dict(cases=ncases,b4_killed=nb4,impossible=nimp,closure_killed=nclos)
    return sorted(jobs), counts, stats

def one(task):
    kind,q,t,m,A,mu,rho=task
    Delta=2*q+t; K=(m*Delta+rho)//(q+Delta)+1
    cl,nid=build_cnf(q,t,m,rho,A,mu,K)
    txt=f"p cnf {nid} {len(cl)}\n" + ''.join(' '.join(map(str,c))+' 0\n' for c in cl)
    sha=hashlib.sha256(txt.encode()).hexdigest()
    certdir=os.path.join(HERE,'certs','t32'); os.makedirs(certdir,exist_ok=True)
    name=f"t32_{kind}_q{q}_m{m}_rho{rho}_A{'-'.join(map(str,A))}_mu{len(mu)}_K{K}_{sha[:12]}.cnf"
    path=os.path.join(certdir,name)
    open(path,'w').write(txt)
    with Cadical195(bootstrap_with=cl) as s: sat_c=s.solve()
    with Kissat404(bootstrap_with=cl) as s: sat_k=s.solve()
    return dict(kind=kind,q=q,t=t,m=m,rho=rho,A=A,mu=mu,K=K,Delta=Delta,
                nvars=nid,nclauses=len(cl),sha256=sha,cadical=sat_c,kissat=sat_k,file=name)

def main():
    jobs,counts,stats=build_jobs()
    print('small-q kill counts',dict(counts)); print('A1 stats',stats)
    print('unique jobs',len(jobs),Counter(j[0] for j in jobs))
    tasks=[]
    for (kind,q,t,m,A,mu) in jobs:
        for rho in range(m-1): tasks.append((kind,q,t,m,A,mu,rho))
    print('total CNF tasks',len(tasks),flush=True)
    t0=time.time(); recs=[]
    with Pool(3) as pool:
        for i,rec in enumerate(pool.imap_unordered(one,tasks,chunksize=1)):
            recs.append(rec)
            if rec.get('cadical') or rec.get('kissat'): print('SAT!!',rec,flush=True)
            if (i+1)%100==0: print(f'  {i+1}/{len(tasks)} in {time.time()-t0:.1f}s',flush=True)
    recs.sort(key=lambda r:(r['kind'],r['q'],r['m'],r['rho'],r['A'],r['mu']))
    all_unsat=all((not r['cadical']) and (not r['kissat']) for r in recs)
    print(f'done {len(recs)} tasks in {time.time()-t0:.1f}s all_unsat={all_unsat}')
    if not all_unsat: return 1
    with open(os.path.join(HERE,'certs','t32_manifest.jsonl'),'w') as f:
        for r in recs: f.write(json.dumps(r,sort_keys=True)+'\n')
    with open(os.path.join(HERE,'certs','t32_jobs.json'),'w') as f:
        json.dump(dict(counts=dict(counts),stats=stats,
                       jobs=[list(j) for j in jobs]),f,sort_keys=True)
    return 0
if __name__=='__main__': sys.exit(main())

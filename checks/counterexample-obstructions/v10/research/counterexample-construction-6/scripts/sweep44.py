#!/usr/bin/env python3
"""Exact Delta=43 SAT sweep worker for filter survivors.

Reads a shard JSONL of {idx,rho,m,allocs:[[h2..h9],...]} (all allocations passing
the primitive-pair capacity + reflection filters), rebuilds the exact carry-form
CNF (fast builder identical to sat_exist, optional slack-waste for slack<=slack_max),
adds sound reflection-duality clauses and shared unary-counter allocation gates,
and solves with an exact CNF solver.  Writes one JSONL record per call, resume-safe.
All arithmetic exact integers; SAT models are decoded and checked as semigroups.
"""
import os,sys,json,time,argparse,resource
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__))
BASE=os.path.dirname(HERE)
ROOT=os.path.dirname(os.path.dirname(BASE))
sys.path.insert(0,os.path.join(BASE,'lib'))
sys.path.insert(0,os.path.join(ROOT,'.ultramath','smxym6ggh','m2'))
import scan_pq1_hits as sph, pairbound as pb, sat_realise as sr
import engine_fast as ef, engine_opt as eo
import engine as eng_pt
import sat_exist as se, sat_slackk as sk
from pysat.solvers import Solver

def cpu():
    r=resource.getrusage(resource.RUSAGE_SELF)
    return r.ru_utime+r.ru_stime

def add_reflection(clauses, X, dom, rstar, m, q=9):
    """Sound reflection-duality lower bounds l_r+l_{r'} >= q (or q+1).
    r'=(rstar-r) mod m; proved Lemma 3 of m1 (report 5). No new variables."""
    seen=set()
    for r in range(1,m):
        if r==rstar: continue
        rp=(rstar-r)%m
        if rp==0: continue
        key=(min(r,rp),max(r,rp))
        if key in seen: continue
        seen.add(key)
        need=q if (r<=rstar and rp<=rstar) else q+1
        dr=dom[r]; drp=dom[rp]
        for u in dr:
            xu=-X[(r,u)]
            for v in drp:
                if u+v<need:
                    if rp!=r:
                        clauses.append([xu,-X[(rp,v)]])
                    else:
                        clauses.append([xu])

def build_call(m,q,rho,lm,n,pq,slack,allocs_dict,engine='fast',slack_max=4,reflection=True):
    if engine=='fast':
        built=ef.build_base_fast(m,q,rho,lm,n,pq=pq)
    elif engine=='pt':
        built=eng_pt.build_cnf_pt(m,q,rho,lm,n,pq=pq)
    elif engine=='m2':
        if slack<=slack_max:
            built=sk.build_cnf_slackk(m,q,rho,lm,n,pq=pq,slack=slack)
        else:
            built=se.build_cnf_exist(m,q,rho,lm,n,pq=pq)
    else:
        built=se.build_cnf_exist(m,q,rho,lm,n,pq=pq)
    if built is None:
        return None
    cnf,X,dom,rstar,eps=built
    clauses=list(cnf.clauses); nv=cnf.nv
    if reflection:
        add_reflection(clauses,X,dom,rstar,m,q)
    sels,nv=eo.add_shared_alloc_gates(clauses,X,lm,rstar,m,allocs_dict,nv)
    return clauses,nv,X,dom,rstar,eps,sels

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--shard',required=True)
    ap.add_argument('--out',required=True)
    ap.add_argument('--engine',default='fast',choices=['fast','pt','m2','exist'])
    ap.add_argument('--solver',default='glucose42')
    ap.add_argument('--slack-max',type=int,default=4)
    ap.add_argument('--no-reflection',action='store_true')
    ap.add_argument('--limit',type=int,default=0)
    args=ap.parse_args()
    # load hits & bounds cache from pinned m2 package (recomputed deterministically)
    cnt,hits=sph.partition_hits(9,44)
    cache={}
    cache_path=os.path.join(ROOT,'.ultramath','smxz9scs6','m2','certs','bounds_cache_delta44.jsonl')
    for line in open(cache_path):
        if line.strip():
            r=json.loads(line); cache[(tuple(r['n']),r['m'])]=r['bounds']
    done=set()
    if os.path.exists(args.out):
        for line in open(args.out):
            if line.strip():
                r=json.loads(line); done.add((r['idx'],r['rho']))
    tasks=[json.loads(x) for x in open(args.shard) if x.strip()]
    out=open(args.out,'a',buffering=1)
    proc=0; counts=Counter()
    for rec in tasks:
        idx,rho=rec['idx'],rec['rho']
        if (idx,rho) in done: continue
        if args.limit and proc>=args.limit: break
        h=hits[idx]; m=h['m']; aq=h['alpha_q']
        nlev=pb.level_counts(h['lam'],aq); nvec=tuple(nlev[u] for u in range(1,10))
        slack=cache[(nvec,m)][rho]-aq
        lm=Counter({9-d:mult for d,mult in h['lam'].items()}); lm[9]+=m-1-h['h']
        allocs=[{1:0,2:a[0],3:a[1],4:a[2],5:a[3],6:a[4],7:a[5],8:a[6],9:a[7]} for a in rec['allocs']]
        t0=cpu()
        built=build_call(m,9,rho,lm,h['n'],1,slack,allocs,engine=args.engine,
                         slack_max=args.slack_max,reflection=not args.no_reflection)
        tb=cpu()-t0
        if built is None:
            status='E'; meta={}
        else:
            clauses,nv,X,dom,rstar,eps,sels=built
            t1=cpu()
            with Solver(name=args.solver,bootstrap_with=clauses) as s:
                sat=s.solve()
                model=s.get_model() if sat else None
            ts=cpu()-t1
            meta=dict(nvars=int(nv),nclauses=len(clauses),nallocs=len(allocs),
                      build_cpu=round(tb,6),solve_cpu=round(ts,6),solver=args.solver,
                      engine=args.engine,reflection=(not args.no_reflection))
            if not sat:
                status='U'
            else:
                status='S'
                lev=sr.decode(model,X,dom,m)
                chk=sr.check_semigroup(m,9,rho,lev)
                p=chk.get('prim_by_level',{})
                e=sum(p.values())+1
                ell=9+sum(9-lev[r] for r in range(1,m))
                W=e*ell-(9*m-rho)
                # verify H-level counts match some allowed allocation
                Hcnt=Counter(lev[r] for r in range(rstar+1,m))
                match=any(all(Hcnt.get(v,0)==hd.get(v,0) for v in range(1,10)) for hd in allocs)
                meta.update(check=chk,W=W,e=e,ell=ell,alloc_match=match,
                            lev=[lev[r] for r in range(m)])
        outrec=dict(idx=idx,rho=rho,m=m,status=status,**meta)
        out.write(json.dumps(outrec,sort_keys=True)+'\n')
        counts[status]+=1; proc+=1
        if proc%50==0:
            print(f"shard progress {proc} counts={dict(counts)}",flush=True)
    out.close()
    print(f"SHARD DONE {args.shard} processed={proc} counts={dict(counts)}",flush=True)

if __name__=='__main__':
    main()

#!/usr/bin/env python3
"""Adversarial fixed-deficit realization test for q=9, Delta=41 formal hits.

For a hit (lambda, m, rho), builds the exact level-multiplicity carry-form CNF
and enforces W < 0 directly (D >= floor((41 m + rho)/50)+1).  It does NOT
assume the hit's primitive count n or p_q=1; any SAT model would be a genuine
numerical semigroup with W<0 (a Wilf counterexample), verified from the raw
Apery set.
"""
import sys, os, time, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import profile_sat as PS
from pysat.solvers import Solver

def q9_raw_verify(m, rho, lev, q=9):
    Delta=41
    assert sum(q-lev[r] for r in range(1,m)) == Delta
    rstar, eps = PS.rho_params(m, rho)
    assert lev[rstar]==q
    k=[0]*m
    for r in range(1,m):
        assert 1+eps[r] <= lev[r] <= q
        k[r]=lev[r]-eps[r]
    for r in range(1,m):
        for s in range(r,m):
            t=(r+s)%m
            if t==0: continue
            delta=1 if r+s>=m else 0
            assert k[t] <= k[r]+k[s]+delta
    w=[0]+[r+m*k[r] for r in range(1,m)]
    c=max(w[r]-m for r in range(1,m))+1
    assert c==q*m-rho, (c,q*m-rho)
    g=sum(k[1:]); ell=c-g
    assert ell==q+Delta, (ell,q+Delta)
    prim=[]
    for t in range(1,m):
        dec=any(w[r]+w[s]==w[t] for r in range(1,m) for s in range(r,m) if (r+s)%m==t)
        if not dec: prim.append(t)
    e=1+len(prim); D=m-e
    W=e*ell-c
    assert W==m*Delta+rho-D*(q+Delta)
    return dict(m=m,rho=rho,c=c,g=g,ell=ell,e=e,D=D,W=W,prim=prim,lev=lev[1:])

def solve_hit(q, lam_list, m, rho, emit=None):
    built,why=PS.build_profile_cnf(m,q,rho,lam_list)
    if built is None: return ('empty',why,None,None)
    cnf,X,dom,rstar,eps=built
    if emit:
        with open(emit,'w') as f:
            f.write(f"p cnf {cnf.nv} {len(cnf.clauses)}\n")
            for cl in cnf.clauses: f.write(' '.join(map(str,cl))+' 0\n')
    t0=time.time()
    with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
        sat=s.solve(); model=s.get_model() if sat else None
    if sat:
        lev=PS.decode_levels(model,X,dom,m)
        res=q9_raw_verify(m,rho,lev)
        return ('SAT',res,cnf.nv,len(cnf.clauses),time.time()-t0)
    return ('UNSAT',None,cnf.nv,len(cnf.clauses),time.time()-t0)

if __name__=='__main__':
    # args: indices...
    M2=os.path.abspath(os.path.join(os.path.dirname(__file__),'..','..','..','smxy17dm3','m2'))
    sys.path.insert(0,M2)
    import scan_pq1_hits as sph, pairbound as pb
    cnt,hits=sph.partition_hits(9,41)
    cache={}
    for line in open(os.path.join(M2,'bounds_cache_delta41.jsonl')):
        r=json.loads(line); cache[(tuple(r['n']),r['m'])]=r['bounds']
    for idx in map(int, sys.argv[1:]):
        h=hits[idx]
        lam=[]
        for d,mult in h['lam'].items(): lam += [int(d)]*mult
        n=pb.level_counts(h['lam'],h['alpha_q']); nvec=tuple(n[u] for u in range(1,10))
        b=cache[(nvec,h['m'])]; aq=h['alpha_q']
        print(f"hit {idx} m={h['m']} lam={h['lam']} alpha={aq} rho={h['rho']} n={h['n']}")
        for rho in range(h['rho'][0],h['rho'][1]+1):
            if b[rho]<aq:
                print('  rho',rho,'bound-killed',b[rho]); continue
            st=solve_hit(9,lam,h['m'],rho)
            print('  rho',rho,'status',st[0], 't', (round(st[4],3) if len(st)>4 else ''), 'nv',st[2],'nc',st[3])
            if st[0]=='SAT':
                print('COUNTEREXAMPLE',st[1])

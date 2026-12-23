#!/usr/bin/env python3
import sys, os, time, itertools, random
HERE=os.path.dirname(os.path.abspath(__file__))
REPO=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
from collections import Counter
sys.path.insert(0, HERE); sys.path.insert(0, REPO+'/.ultramath/smxym6ggh/m2')
import load_residual as lr
import pairbound as pb, regionbound as rb
import primcap_lib as pc
import sat_exist as se, sat_slackk as sk, sat_alloc as sa
from pysat.solvers import Solver
cnt,hits,alive=lr.load_all()
ncache={}
def get_n(i):
    if i not in ncache:
        h=hits[i]; ncache[i]=pb.level_counts(h['lam'],h['alpha_q'])
    return ncache[i]
gccache={}
def get_gc(m,rho):
    if (m,rho) not in gccache: gccache[(m,rho)]=pc.geom_caps(m,rho)
    return gccache[(m,rho)]
def call_killed(i,rho):
    h=hits[i]; m=h['m']; aq=h['alpha_q']; n=get_n(i)
    rem=h['n']-n[1]-1
    caps=rb.region_caps_split(m,rho); gc=get_gc(m,rho); n9=n[9]
    for hs in itertools.product(*[range(n[u]+1) for u in range(2,9)]):
        s=sum(hs); h9=rho-s
        if h9<0 or h9>n9-1: continue
        hd={1:0,2:hs[0],3:hs[1],4:hs[2],5:hs[3],6:hs[4],7:hs[5],8:hs[6],9:h9}
        if not rb.allocation_ok(n,hd,caps,n9): continue
        if pc.primcap_ok_for_h(n,hd,m,rho,gc,aq,rem):
            return False,None
    return True,(m,rho,n,aq,rem)
random.seed(999)
sample=random.sample(alive,120)
killed=[]
for i,rho in sample:
    k,info=call_killed(i,rho)
    if k: killed.append((i,rho,info))
print('of',len(sample),'sampled alive calls killed by primcap:',len(killed))
# cross-check first 20 killed with exact base CNF (sat_exist) and slackk
for idx,(i,rho,info) in enumerate(killed[:20]):
    h=hits[i]; m=h['m']; aq=h['alpha_q']; n=get_n(i)
    lm=Counter({9-d:mu for d,mu in h['lam'].items()}); lm[9]+=m-1-h['h']
    nd={u:n[u] for u in range(1,10)}
    key=(m,rho)
    caps=rb.region_caps_split(m,rho)
    allocs=sa.get_allocations(nd,m,rho,aq,caps=caps)
    b=pb.compute_bounds(n,m,capped=True)[rho]
    slack=b-aq
    t0=time.time()
    res,inf=sa.solve_call_single(m,9,rho,lm,h['n'],1,aq,slack,allocs,solver_name='cadical195',slack_max=4)
    # also base CNF without alloc gating if small slack? use build_cnf_exist direct
    built=se.build_cnf_exist(m,9,rho,lm,h['n'],pq=1)
    if built is None:
        base='empty'
    else:
        cnf=built[0]
        with Solver(name='cadical195',bootstrap_with=cnf.clauses) as s:
            base='sat' if s.solve() else 'unsat'
    print(idx,'call',(i,rho),'m',m,'aq',aq,'rem',info[4],'A_allocs',len(allocs),'single',res,'base',base,'t',round(time.time()-t0,3),flush=True)

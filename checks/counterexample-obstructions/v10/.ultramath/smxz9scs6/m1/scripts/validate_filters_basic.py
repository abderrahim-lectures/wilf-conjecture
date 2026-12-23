#!/usr/bin/env python3
"""Validate geom_caps and pair_caps_by_target upper bounds by brute force;
validate primcap condition on actual q=9 p_q=1 semigroups m<=7."""
import sys, os, itertools, random
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__))
REPO=os.path.abspath(os.path.join(HERE,'..','..','..','..'))
sys.path.insert(0, HERE)
sys.path.insert(0, REPO+'/.ultramath/smxym6ggh/m2')
sys.path.insert(0, REPO+'/.ultramath/smxym6ggh/m1/scripts')
import primcap_lib as pc, refl_lib as rl
import sat_realise as sr
import enumerate_q9_kunz as eqk

# 1. brute force geometry caps
def brute_geom(m,rho):
    rstar=m-1-rho
    counts=Counter()
    for r in range(1,m):
        for s in range(r,m):
            t=(r+s)%m
            regs=[]
            # classify
            rL=r<=rstar; sL=s<=rstar
            if rL and sL:
                kap=sr.kappa(r,s,[1 if x+rstar+1>=m else 0 for x in range(m)])
                # or direct: 0 if r+s<=rstar else 1
                kap=0 if r+s<=rstar else 1
                cat='LL%d'%kap
            elif (not rL) and (not sL):
                a=r-rstar; b=s-rstar
                kap=-1 if a+b<=rho+1 else 0
                cat='HH%d'%kap
            else:
                cat='LH'
            counts[cat]+=1
            if t!=0: counts[cat+'_nz']+=1
            if t==0: counts[cat+'_t0']+=1
    return counts

bad=0
for m in range(4,31):
    for rho in range(0,m-1):
        gc=pc.geom_caps(m,rho)
        b=brute_geom(m,rho)
        expected=dict(A_lo=b['LL0'], A_hi=b['LL1'], A_hi_nz=b['LL1_nz'], LL_diag=b['LL1_t0'],
                      LH_tot=b['LH'], LH_nz=b['LH_nz'], LH_diag=b['LH_t0'],
                      B_lo=b['HH-1'], B_hi=b['HH0'], B_lo_nz=b['HH-1_nz'], HH10_0=b['HH-1_t0'])
        # note LL0 has no t0 since r+s<=rstar<m; HH0 no t0
        if gc != expected:
            bad+=1; print('GEOM MISMATCH',m,rho,gc,expected); break
    if bad: break
print('geometry caps brute-force m=4..30 all rho:', 'OK' if bad==0 else 'BAD')

# 2. random arbitrary level assignments: pair_caps_by_target >= exact potential pairs per target level
random.seed(5)
bad2=0; checked=0
for trial in range(2000):
    m=random.randint(5,25); rho=random.randint(0,m-2); rstar=m-1-rho
    eps=[1 if r>rstar else 0 for r in range(m)]
    q=9
    # random levels respecting eps and r* level9 (not necessarily Kunz valid)
    lev=[0]*m
    for r in range(1,m):
        lev[r]=q if r==rstar else random.randint(1+eps[r],q)
    n={u:sum(1 for r in range(1,m) if lev[r]==u) for u in range(1,q+1)}
    h={u:sum(1 for r in range(rstar+1,m) if lev[r]==u) for u in range(1,q+1)}
    h[1]=0
    gc=pc.geom_caps(m,rho)
    P=pc.pair_caps_by_target(n,h,m,rho,gc)
    exact=[0]*(q+1)
    for r in range(1,m):
        for s in range(r,m):
            t=(r+s)%m
            if t==0: continue
            kap=sr.kappa(r,s,eps)
            v=lev[r]+lev[s]+kap
            if 1<=v<=q: exact[v]+=1
    for v in range(1,q+1):
        if P[v] < exact[v]:
            bad2+=1; print('PAIRCAP BAD',m,rho,lev,v,P[v],exact[v]); break
        checked+=1
    if bad2: break
print('random pair capacity upper bounds trials=2000 checks=%d:'%checked, 'OK' if bad2==0 else 'BAD')

# 3. actual q=9 p_q=1 semigroups m<=7: allocation must pass primcap+refl
bad3=0; tot=0; passprim=0
for m in range(4,8):
    vecs=eqk.enumerate_kunz(m)
    for v in vecs:
        a=eqk.analyze_vec(m,(0,)+v)
        if a is None: continue
        if a['prim'].get(9,0)!=1: continue
        tot+=1
        lev=a['lev']; rho=a['rho']; rstar=a['rstar']
        n={u:sum(1 for r in range(1,m) if lev[r]==u) for u in range(1,10)}
        h={u:sum(1 for r in range(rstar+1,m) if lev[r]==u) for u in range(1,10)}
        h[1]=0
        aq=n[9]-1
        nprim=sum(a['prim'].values())  # primitive elements? prim includes p_9, p_levels; plus m?
        # actual hit n: number primitive elements in L = e-1; e=1(m)+sum prim_apery
        # check: rem = sum prim at levels 2..8 = n - n1 -1
        rem=sum(a['prim'].get(u,0) for u in range(2,9))
        n_hit=rem+n[1]+1
        gc=pc.geom_caps(m,rho)
        ok=pc.primcap_ok_for_h(n,h,m,rho,gc,aq,rem)
        okr=rl.reflection_ok_counts(n,h,m,rho)
        if ok: passprim+=1
        if not ok or not okr:
            bad3+=1; print('ACTUAL FAIL',m,rho,lev,dict(a['prim']),n,h,ok,okr); break
    if bad3: break
print('actual m<=7 p_q=1 vectors',tot,'primcap passed',passprim,'bad',bad3)

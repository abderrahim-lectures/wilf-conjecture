#!/usr/bin/env python3
"""Exhaustive realization scan over all 3-var downsets of size <= Nmax.
Usage: python3 verify_realization_scan.py [Nmax] (default 14)
All assertions exact integers."""
import sys, json, time
from gen_by_size import gen_downsets_n3
from lib import divset_invariants, invariants_from_gens
from inject import find_injection
from realize import lift_feasible

def run(Nmax=14, save=True):
    T0=time.time(); counts={}; total_with3=total_inj=total_feas=0; all_infeas=[]; wildinj=0
    for size,cur in gen_downsets_n3(Nmax):
        cnt3=cntinj=feas=0; infeas=[]; minm=None
        for X in cur:
            if sum(1 for u in X if sum(u)==1)!=3: continue
            cnt3+=1
            phi=find_injection(X,3,size)
            if phi is None: continue
            cntinj+=1
            inv=divset_invariants(X); marg=inv['margin']
            if minm is None or marg<minm: minm=marg
            if marg<0: wildinj+=1
            ok,k=lift_feasible(X,phi,size,return_k=True)
            if ok:
                feas+=1
                W=[(phi[i]%size)+size*k[i] for i in range(3)]
                sinv=invariants_from_gens([size]+W)
                fvals={u[0]*W[0]+u[1]*W[1]+u[2]*W[2] for u in X}
                assert sinv['e']==4, ('lifted semigroup not e=4',size,phi,k,W,sinv['e'])
                assert fvals==set(sinv['w']), ('Apéry mismatch',size,phi,k,W)
                assert sinv['d']==size-4
                assert 4*sinv['vm']-2*sinv['d']>=0
            else:
                infeas.append(dict(m=size,margin=marg,vm=inv['vm'],D=inv['D'],phi=list(phi),X=[list(u) for u in sorted(X)]))
        counts[size]=dict(total=len(cur),with3=cnt3,injective=cntinj,feasible=feas,infeasible=len(infeas),
                          wild_injective=wildinj,min_injective_margin=minm)
        total_with3+=cnt3; total_inj+=cntinj; total_feas+=feas; all_infeas.extend(infeas)
        print(f'size {size}: downsets={len(cur)} with3={cnt3} inj={cntinj} feas={feas} infeas={len(infeas)} '
              f'wild_inj={wildinj} min_inj_margin={minm} time={time.time()-T0:.1f}',flush=True)
    # Expected exact totals (computed and cross-checked in this package)
    if Nmax<=14:
        assert total_with3==8633 and total_inj==3812 and total_feas==3809 and len(all_infeas)==3
        assert wildinj==0
        assert sorted(x['m'] for x in all_infeas)==[14,14,14]
        for x in all_infeas:
            assert x['margin']==4 and x['vm']==6 and x['D']==10
    if Nmax==16:
        assert total_with3==25594 and total_inj==7538 and total_feas==7535 and len(all_infeas)==3
    out=dict(Nmax=Nmax,counts=counts,total_with3=total_with3,total_injective=total_inj,
             total_feasible=total_feas,total_infeasible=len(all_infeas),wild_injective=wildinj,
             infeasible=all_infeas)
    if save:
        with open(f'realization_scan_verified_{Nmax}.json','w') as f:
            json.dump(out,f,indent=1)
    print(f'REALIZATION SCAN Nmax={Nmax} PASSED: with3={total_with3} injective={total_inj} '
          f'feasible={total_feas} infeasible={len(all_infeas)} wildinj={wildinj} time={time.time()-T0:.1f}')
    return out

if __name__=='__main__':
    N=int(sys.argv[1]) if len(sys.argv)>1 else 14
    run(N)

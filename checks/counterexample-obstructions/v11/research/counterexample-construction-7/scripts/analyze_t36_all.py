#!/usr/bin/env python3
"""Exact diagnostic: apply CC6 L1-L3 + B_match + parity + closure to the
t=36 q=41..52 classified job lists. Exact integers only."""
import os, sys, json
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
M8 = os.path.join(ROOT, '.ultramath', 'smxz9scs6', 'm8')
sys.path.insert(0, M8)
import m8_verify_helpers as H
from classify_highq import parse_lines
import a1_branch_t36 as A1B

T = 36

def count_filters():
    recs = parse_lines([os.path.join(M8,'logs','sq_t36_k3_q41_61.out'),
                        os.path.join(M8,'logs','sq_t36_k3dh.out'),
                        os.path.join(M8,'logs','sq_t36_k4dh.out')])
    recs = [r for r in recs if r[1] <= 145]
    per_kind = Counter()
    all_jobs = []
    for kind,q,A,mu,d in recs:
        lam = [q-a for a in A] + list(mu)
        h,pa,pp,pm,zp = H.pair_counts_full(lam,q)
        bm = H.bad_m_exact(q,T,h,pa,pp,pm,zp)
        if not bm: continue
        Delta=2*q+T
        Mmu = mu[0] if mu else 0
        for m in bm:
            maxD0 = m*Delta//(q+Delta)
            if H.b_match(q,lam,h,m) <= maxD0:
                per_kind[(kind,'Bmatch')] += 1; continue
            if H.parity_kill(q,A,mu,h,m):
                per_kind[(kind,'parity')] += 1; continue
            if kind == 'K3_SURV':
                A1,A2,A3 = A
                M0 = max(q-A3, Mmu)
                clo = (q-A1-A2-1 > M0) and (q-2*A1-1 > M0)
                if clo and A3-1 > Mmu:
                    per_kind[(kind,'L1')] += 1; continue
                if clo and m % 3 != 0:
                    per_kind[(kind,'closure%3')] += 1; continue
            elif kind == 'K3DH_SURV':
                A1,A2,A3 = A
                Mother = max(q-A2, q-A3, Mmu)
                inv = (q - 2*A1 - 1 > Mother)
                Trest = sum(1 for x in mu if x >= A2-1)
                if inv and m % 2 != 0:
                    per_kind[(kind,'inv_odd')] += 1; continue
                if inv and Trest == 1:
                    per_kind[(kind,'L2')] += 1; continue
            elif kind == 'K4DH_SURV':
                A1,A2,A3,A4 = A
                Mother = max(q-A2, q-A3, q-A4, Mmu)
                inv = (q - 2*A1 - 1 > Mother)
                inv2 = all(q - A1 - Ai - 1 > Mmu for Ai in (A2,A3,A4))
                if inv and inv2:
                    per_kind[(kind,'L3')] += 1; continue
                if inv and m % 2 != 0:
                    per_kind[(kind,'inv_odd')] += 1; continue
            else:
                raise AssertionError(kind)
            per_kind[(kind,'RESID')] += 1
            all_jobs.append((kind,q,A,mu,m))
    st, ajobs = A1B.run(T, verbose=False)
    for (q,m,A,mu) in sorted(ajobs):
        lam=[q-a for a in A]+list(mu)
        h,pa,pp,pm,zp = H.pair_counts_full(lam,q)
        bm = H.bad_m_exact(q,T,h,pa,pp,pm,zp)
        if m not in bm: continue
        Delta=2*q+T
        maxD0 = m*Delta//(q+Delta)
        if H.b_match(q,lam,h,m) <= maxD0:
            per_kind[('K3A1','Bmatch')] += 1; continue
        if H.parity_kill(q,A,mu,h,m):
            per_kind[('K3A1','parity')] += 1; continue
        A1,A2,A3 = 1,A[1],A[2]
        Mmu=mu[0] if mu else 0
        M0=max(q-A3,Mmu)
        clo=(q-A1-A2-1>M0) and (q-2*A1-1>M0)
        if clo and A3-1>Mmu:
            per_kind[('K3A1','L1')] += 1; continue
        if clo and m%3!=0:
            per_kind[('K3A1','closure%3')] += 1; continue
        per_kind[('K3A1','RESID')] += 1
        all_jobs.append(('K3A1',q,A,mu,m))
    kinds = sorted(set(k for k,f in per_kind))
    filters = ['Bmatch','parity','L1','L2','L3','closure%3','inv_odd','RESID']
    print('kind       '+' '.join(f'{f:>10}' for f in filters))
    for kind in kinds:
        row = [per_kind[(kind,f)] for f in filters]
        print(f'{kind:10} '+' '.join(f'{x:10d}' for x in row))
    resid_by_q = Counter()
    for kind,q,A,mu,m in all_jobs:
        resid_by_q[(kind,q)] += 1
    print('total residual (shape,m):', len(all_jobs))
    print('residual by kind,q:')
    for k in sorted(resid_by_q): print(' ',k,resid_by_q[k])
    rho_load = sum(m-1 for _,_,_,_,m in all_jobs)
    print('residual rho workload:', rho_load)
    return all_jobs

if __name__ == '__main__':
    jobs = count_filters()
    out = os.path.join(HERE, '..', 'work', 't36_q41_52_residual_after_L1L3.jsonl')
    with open(out,'w') as f:
        for kind,q,A,mu,m in sorted(jobs,key=lambda x:(x[1],x[2],x[3],x[4],x[0])):
            f.write(json.dumps(dict(kind=kind,q=q,A=list(A),mu=list(mu),m=m),sort_keys=True)+'\n')
    print('wrote',out)

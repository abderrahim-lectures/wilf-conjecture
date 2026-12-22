#!/usr/bin/env python3
"""Independent exhaustive enumeration of all q=9 Kunz vectors for small multiplicity m.

Kunz coordinates x_r=k_r in [1,9] (r=1..m-1) with x_t <= x_r + x_s + delta,
delta=1 iff r+s>=m.  q=max_r x_r (proved: max Apery w_r = r*+m q, q=ceil(c/m)).
For each q=9 vector compute rho, levels l_r=x_r+eps_r, primitive counts by level
via exact carry equality, and verify:
  - level-closure Kneser cumulative inequalities on n_u;
  - pair-bound N(rho) >= alpha_q if p_q=1;
  - regional closure CNF is SAT (for m<=7 sample) / witness assignment accepted.
"""
import sys, os, json, argparse
from collections import Counter
HERE=os.path.dirname(os.path.abspath(__file__))
REPO='/workspace/nucleus/work/projects/p-590e6c644d0a4aeea51d2cfd34553141/repo'
sys.path.insert(0, HERE)
sys.path.insert(0, REPO+'/.ultramath/smxy17dm3/m2')
import sat_realise as sr
import pairbound as pb
import closure_lib as cl

def enumerate_kunz(m):
    x=[0]*m
    out=[]
    # precompute pairs (i,j) with i+j<=r or i+j>=m and (i+j)%m <= r
    def ok_at(r):
        # check all pairs 1<=i<=j<=r
        for i in range(1,r+1):
            for j in range(i,r+1):
                t=(i+j)%m
                if t==0 or t>r: continue
                delta=1 if i+j>=m else 0
                if x[t] > x[i]+x[j]+delta:
                    return False
        return True
    def rec(r):
        if r==m:
            if max(x[1:])==9:
                out.append(tuple(x[1:]))
            return
        for v in range(1,10):
            x[r]=v
            if ok_at(r):
                rec(r+1)
        x[r]=0
    # symmetry? no
    rec(1)
    return out

def analyze_vec(m,x):
    w=[r+m*x[r] for r in range(m)]
    maxw=max(w); c=maxw-m+1
    q=(c+m-1)//m
    if q!=9: return None
    rho=q*m-c
    rstar,eps=sr.rho_params(m,rho)
    lev=[0]+[x[r]+eps[r] for r in range(1,m)]
    assert lev[rstar]==9, (m,x,rho,rstar,lev)
    # Kunz carry inequalities verified by construction? verify exact kappa
    for r in range(1,m):
        for s in range(r,m):
            t=(r+s)%m
            if t==0: continue
            if lev[t] > lev[r]+lev[s]+sr.kappa(r,s,eps):
                return None
    # primitive counts
    prim=Counter()
    for t in range(1,m):
        dec=False
        for r in range(1,m):
            for s in range(r,m):
                if (r+s)%m!=t: continue
                if lev[t]==lev[r]+lev[s]+sr.kappa(r,s,eps):
                    dec=True; break
            if dec: break
        if not dec: prim[lev[t]]+=1
    return dict(m=m,q=9,rho=rho,rstar=rstar,lev=lev,prim=prim,x=list(x),c=c)

def kneser_ok(m,n_by_level):
    N=[0]*10
    for k in range(1,10): N[k]=N[k-1]+n_by_level[k]
    for u in range(1,10):
        for v in range(u,10):
            if N[u]==0 or N[v]==0: continue
            ub=u+v+1
            if ub<=9:
                lb=min([m]+[d*(((N[u]+d-1)//d)+((N[v]+d-1)//d)-1) for d in range(1,m+1) if m%d==0])
                if lb>N[ub]+1: return False
    return True

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--maxm',type=int,default=7)
    ap.add_argument('--check_cnf',action='store_true')
    ap.add_argument('--out',default=None)
    args=ap.parse_args()
    summary={}
    for m in range(4,args.maxm+1):
        vecs=enumerate_kunz(m)
        q9=[v for v in vecs if max(v)==9]
        pq1=[]; bad_kneser=0; bad_bound=0; bad_cnf=0; cnf_checked=0; bad_refl=0
        for v in vecs:
            a=analyze_vec(m,(0,)+v)
            if a is None: continue
            if a['prim'].get(9,0)==1:
                pq1.append(a)
                lm=Counter(a['lev'][1:])
                aq=lm[9]-1
                n=1+sum(cnt for lv,cnt in a['prim'].items() if lv<9)
                nb=[0]*10
                for lv,cnt in lm.items(): nb[lv]=cnt
                if not kneser_ok(m,nb): bad_kneser+=1
                rs=a['rstar']; lv=a['lev']
                for rr in range(1,m):
                    if rr==rs: continue
                    rp=(rs-rr)%m
                    if rp==0: continue
                    need=9 if (rr<=rs and rp<=rs) else 10
                    if lv[rr]+lv[rp] < need: bad_refl+=1; break
                # pairbound check only for small-ish m to keep time
                if m<=6:
                    lam={9-lv:cnt for lv,cnt in lm.items() if lv<9}
                    nn=pb.level_counts(lam,aq)
                    b=pb.compute_bounds(nn,m,capped=True)
                    if b[a['rho']]<aq: bad_bound+=1
                if args.check_cnf and m<=7 and cnf_checked<200:
                    cnf=cl.build_regional(m,a['rho'],lm)
                    assert cnf is not None
                    ok=cl.solve_cnf(cnf)
                    cnf_checked+=1
                    if not ok: bad_cnf+=1
        maxDelta=0; hist={}
        for a in pq1:
            Delta=sum(9-lv for lv in a['lev'][1:])
            maxDelta=max(maxDelta,Delta)
            hist[Delta]=hist.get(Delta,0)+1
        summary[m]=dict(kunz_q9=len(q9),pq1=len(pq1),maxDelta=maxDelta,
                        bad_kneser=bad_kneser,bad_refl=bad_refl,bad_bound=bad_bound,bad_cnf=bad_cnf,cnf_checked=cnf_checked,
                        delta_hist={str(k):v for k,v in sorted(hist.items())})
        print(f"m={m}: q9_kunz={len(q9)} pq1={len(pq1)} maxDelta={maxDelta} bad_kneser={bad_kneser} bad_refl={bad_refl} bad_bound={bad_bound} bad_cnf={bad_cnf} cnf_checked={cnf_checked}", flush=True)
    if args.out:
        open(args.out,'w').write(json.dumps(summary,indent=1,sort_keys=True))

if __name__=='__main__':
    main()

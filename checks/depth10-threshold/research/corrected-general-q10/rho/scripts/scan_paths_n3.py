#!/usr/bin/env python3
"""Search exact concentrated n=3 semigroups in window of a given Boolean path
for strong gap<0 with rho<278. Uses conc.analyze exact."""
import sys, time, math
from fractions import Fraction
sys.path.insert(0,'../../../.ultramath/smxw5r45s/m8')
sys.path.insert(0,'scripts')
from conc import analyze
from pp_small_gap import feasible_interval
from paths import active

def act_from_path(q,p):
    # p tuple length R-1 active rows 2..R
    return [(idx+2, a-1) for idx,a in enumerate(p)]

def window(m,rho,act):
    L=1; U=m-rho-1
    for r,k in act:
        num=k*m-rho
        l=(num+r-1)//r if num>=0 else -((-num)//r)
        u=((k+1)*m-rho-1)//r
        if l>L: L=l
        if u<U: U=u
    return L,U

def scan(q,p,rho_lim=278,verbose=False,max_triples=20_000_000):
    act=act_from_path(q,p)
    iv=feasible_interval(act)
    if iv is None: return None
    slo,loo,shi,hio=iv
    # s in [slo,shi] with open flags; require s>=0
    # m bounds for 0<rho<rho_lim: rho/m in (slo,shi) roughly
    # use safe: m between rho/shi and rho/slo; handle slo=0
    tested=0; t0=time.time(); best=None
    for rho in range(1,rho_lim):
        if slo==0:
            mmin=2
        else:
            # need rho/m > slo => m < rho/slo
            mmin=2
        if shi==0: continue
        # m <= rho/slo if slo>0 else infinity; m >= rho/shi (open/closed)
        mmax = int(rho/slo)+2 if slo>0 else 10**9
        # lower bound rho/m < shi => m > rho/shi
        mmin = max(mmin, int(rho/shi) if shi>0 else 2)
        if mmin>mmax: continue
        # cap mmax for sanity? no
        if mmax>2000000:
            print("WARN huge mmax",mmax,"rho",rho,"slo",slo,"shi",shi); mmax=2000000
        for m in range(mmin, mmax+1):
            if rho>=m: continue
            L,U=window(m,rho,act); W=U-L
            if W<1: continue
            # n=3: w=t2-t1 >=1; t1 in [L, U-w]; w up to W
            for w in range(1, W+1):
                for t1 in range(L, U-w+1):
                    tested+=1
                    if tested>max_triples:
                        print("MAXTRIPLES reached",tested); return best
                    if math.gcd(math.gcd(m,t1),w)!=1: continue
                    out=analyze(m,[t1,t1+w],rho,q=q)
                    if out and out[0]['strong_gap']<0:
                        sg=out[0]['strong_gap']; G=out[0]['G']
                        if best is None or rho<best[0]:
                            best=(rho,m,t1,w,sg,G)
                            print("FOUND rho",rho,"m",m,"t",t1,t1+w,"q",q,"sg",sg,"G",G,"tested",tested,flush=True)
    print(f"scan q={q} path={p} rho<{rho_lim}: tested={tested} time={time.time()-t0:.2f} best={best} srange=({slo},{shi})",flush=True)
    return best

if __name__=='__main__':
    # examples
    paths={
      27:[(2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3),
          (2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4)],
      29:[(1,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3),
          (2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3),
          (2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4,4)],
      30:[(2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3),
          (2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,4,4,4,4,4,4,4,4,4)],
    }
    for q,ps in paths.items():
        for p in ps:
            scan(q,p)

#!/usr/bin/env python3
"""Scan capacity-only analytic bound D = K-nLp+(n-q)*capsum_{q-1}-q*capsum_q."""
import sys,time,argparse
from math import comb
from multiprocessing import Pool
sys.path.insert(0,'.')
from aggmodel import cap_dp, multiset_count, Kfun

def profiles_p0(n,q):
    def rec(level,rem):
        if level==q-2:
            yield (rem,); return
        for v in range(rem+1):
            for tail in rec(level+1,rem-v): yield (v,)+tail
    for p1 in range(1,n+1):
        for rest in rec(2,n-p1): yield (p1,)+rest+(0,)

def capsums(p,q):
    n=sum(p); Lp=sum((j-1)*p[j-1] for j in range(1,q))
    b1=p[0]-1
    b={j:p[j-1] for j in range(2,q) if p[j-1]>0}
    dp=cap_dp(q,b)
    cq=0; cqm1=0
    for r in range(2,q+1):
        for k in range(0,r+1):
            n1=r-k
            ways1=multiset_count(b1,n1)
            if not ways1: continue
            S2max=q+2*k-r-1+ (r-1) # loose
            for S2 in range(0,min(len(dp[0]), q+2*k+2)):
                c2=dp[k][S2] if k<=q else 0
                if not c2: continue
                cap=ways1*c2
                S=S2+n1; c1=n1+1-r
                lo=max(r, S+min(0,c1), 2); hi=min(q, S+r-1)
                if lo<=hi:
                    if lo<=q<=hi: cq+=cap
                    if lo<=q-1<=hi: cqm1+=cap
    return cq,cqm1,Lp

def one(args):
    q,n,p=args
    cq,cqm1,Lp=capsums(p,q)
    K=Kfun(q,n)
    D=K - n*Lp + (n-q)*cqm1 - q*cq
    return D,p,cq,cqm1

def main():
    ap=argparse.ArgumentParser(); ap.add_argument('q',type=int); ap.add_argument('nlo',type=int); ap.add_argument('nhi',type=int)
    ap.add_argument('--procs',type=int,default=4); ap.add_argument('--limit',type=int,default=0)
    a=ap.parse_args()
    tasks=[]
    for n in range(a.nlo,a.nhi+1):
        for p in profiles_p0(n,a.q):
            tasks.append((a.q,n,p))
    if a.limit: tasks=tasks[:a.limit]
    t0=time.time(); bad=[]; mn=(10**99,None); cnt=0
    with Pool(a.procs) as pool:
        for D,p,cq,cqm1 in pool.imap_unordered(one,tasks,chunksize=128):
            cnt+=1
            if D<mn[0]: mn=(D,p,cq,cqm1)
            if D<=0 and p[1]>0: # non-support-{1,2}? support{1,2} is p2>0 or p2=0 concentrated
                bad.append((D,p,cq,cqm1))
            if cnt%50000==0: print('cnt',cnt,'bad_non12',len(bad),'min',mn,'elapsed %.1f'%(time.time()-t0),flush=True)
    print('q',a.q,'n',a.nlo,a.nhi,'cnt',cnt,'bad_non12',len(bad),'min',mn,'time %.1f'%(time.time()-t0))
    for b in bad[:20]: print('BAD',b)
if __name__=='__main__': main()

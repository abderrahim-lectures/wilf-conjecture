#!/usr/bin/env python3
"""Exact completeness cross-check of search_k.cpp against brute enumeration
for small K (3 and 4): for every realized signature, allowed file contains the
exact (U,V,W) auxiliary tuple(s), dmax=36-(alpha2+min U). Checks found count
equals brute count exactly."""
import itertools, subprocess, os, sys
from collections import defaultdict
HERE=os.path.dirname(os.path.abspath(__file__))
src=open(os.path.join(HERE,'verify_set_formulas.py')).read().split('random.seed')[0]
ns={}; exec(src,ns); lev_eval=ns['lev_eval']; sets_eval=ns['sets_eval']
ROOT=os.path.dirname(HERE)
def brute(m,rho,K):
    tau=m-rho
    if tau-1<K: return {}
    out=defaultdict(list)
    for Delta in itertools.combinations(range(1,tau),K):
        cond,a2,a3,a4,p4=lev_eval(m,rho,list(Delta))
        if not cond or p4!=0: continue
        sa2,sa3,sa4,U,V,W,o,q4,q=sets_eval(m,rho,list(Delta))
        assert (a2,a3,a4)==(sa2,sa3,sa4)
        D2=set(Delta[i]+Delta[j] for i in range(K) for j in range(i,K))
        ncoll=K*(K+1)//2-len(D2)
        cdel=sum(1 for s in D2 if s in set(Delta))
        out[(a2,a3,a4)].append((Delta,U,V,W,ncoll+cdel))
    return out
def run_case(K,m,rho,sig,allowed,dmax,af):
    a2,a3,a4=sig
    with open(af,'w') as f:
        for (U,V,W) in allowed:
            f.write(f"{a2} {a3} {a4} {rho} {dmax} test {U} {V} {W}\n")
    args=[os.path.join(HERE,'search_k'),str(K),str(a2),str(a3),str(a4),'0',str(rho),str(rho),'0','0',str(dmax),'1000000000',af]
    r=subprocess.run(args,capture_output=True,text=True,timeout=120)
    line=[l for l in r.stdout.splitlines() if l.startswith('TOTAL')]
    return int(line[0].split('found=')[1].split()[0]) if line else -1
af=os.path.join(HERE,'tmp_pruning_allow.txt')
ncase=0; fails=0
for K in [3,4]:
    for m in range(K+2, 13 if K==4 else 15):
        for rho in range(0,min(m-2,6)):
            tau=m-rho
            if tau-1<K: continue
            if len(list(itertools.combinations(range(1,tau),K)))>1200: continue
            br=brute(m,rho,K)
            for sig,items in br.items():
                allowed=sorted(set((U,V,W) for (_,U,V,W,_) in items))
                dmax=36-sig[0]-min(U for (U,V,W) in allowed)
                cnt=run_case(K,m,rho,sig,allowed,dmax,af)
                ncase+=1
                if cnt!=len(items):
                    print("MISMATCH",K,m,rho,sig,len(items),cnt); fails+=1
assert fails==0
print(f"PRUNING CROSS-CHECK PASSED: {ncase} (K=3,4) signature cases matched brute force exactly")

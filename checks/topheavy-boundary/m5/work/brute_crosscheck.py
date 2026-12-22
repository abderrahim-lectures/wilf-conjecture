#!/usr/bin/env python3
import itertools, subprocess, os, sys
from collections import defaultdict
src=open('work/set_formulas_check2.py').read().split('random.seed')[0]
ns={}; exec(src,ns); lev_eval=ns['lev_eval']; sets_eval=ns['sets_eval']
def brute(m,rho,K):
    tau=m-rho
    if tau-1<K: return {}
    out=defaultdict(list)  # sig -> list (Delta,U,V,W,defect)
    for Delta in itertools.combinations(range(1,tau),K):
        cond,a2,a3,a4,p4=lev_eval(m,rho,list(Delta))
        if not cond or p4!=0: continue
        sa2,sa3,sa4,U,V,W,o,q4,q=sets_eval(m,rho,list(Delta))
        assert (a2,a3,a4)==(sa2,sa3,sa4)
        # pair defect
        D2=set()
        for i in range(K):
            for j in range(i,K): D2.add(Delta[i]+Delta[j])
        ncoll=K*(K+1)//2 - len(D2)
        cdel=sum(1 for s in D2 if s in set(Delta))
        defect=ncoll+cdel
        out[(a2,a3,a4)].append((Delta,U,V,W,defect))
    return out
def run_case(K,m,rho,sig,allowed,dmax):
    a2,a3,a4=sig
    af=f'work/tmp_allow.txt'
    with open(af,'w') as f:
        for (U,V,W) in allowed: f.write(f"{a2} {a3} {a4} {rho} {dmax} test {U} {V} {W}\n")
    args=['./work/search_k',str(K),str(a2),str(a3),str(a4),'0',str(rho),str(rho),'0','0',str(dmax),'1000000000',af]
    r=subprocess.run(args,capture_output=True,text=True,timeout=60)
    line=[l for l in r.stdout.splitlines() if l.startswith('TOTAL')]
    if not line: return -1
    return int(line[0].split('found=')[1].split()[0])
fails=0; ncase=0
for K in [3,4]:
    # small m,rho with tau-1 >=K and modest combinations
    for m in range(K+2, 13 if K==4 else 15):
        for rho in range(0,min(m-2,6)):
            tau=m-rho
            if tau-1<K: continue
            if len(list(itertools.combinations(range(1,tau),K)))>1200: continue
            br=brute(m,rho,K)
            if not br: continue
            for sig,items in br.items():
                allowed=sorted(set((U,V,W) for (_,U,V,W,_) in items))
                # dmax = max over items of 36-(a2+U)? use 36-a2-minU
                dmax=36-sig[0]-min(U for (U,V,W) in allowed)
                cnt=run_case(K,m,rho,sig,allowed,dmax)
                ncase+=1
                if cnt!=len(items):
                    print(f"MISMATCH K={K} m={m} rho={rho} sig={sig} brute={len(items)} search={cnt} allowed={allowed} dmax={dmax}")
                    fails+=1
                    if fails>10: sys.exit(1)
print("cross-check cases",ncase,"failures",fails)

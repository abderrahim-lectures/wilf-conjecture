#!/usr/bin/env python3
"""Generate positive controls: actual concentrated depth-4 p4=0 semigroups
with defect 0 (forced-both g=C(K+1,2)) for small K, then run inherited
search_k and fast search and check both find the realization."""
import random, heapq, subprocess, os, itertools, sys, json
from math import comb

import os
HERE=os.path.dirname(os.path.abspath(__file__))
PKG=os.path.dirname(HERE)
FAST=os.path.join(PKG,'outputs/search_k9_fast')
INH=os.path.join(PKG,'outputs/search_k_inherited')

def apery(m, Delta):
    gens=[m]+[m+d for d in Delta]
    INF=10**9; dist=[INF]*m; dist[0]=0; pq=[(0,0)]
    while pq:
        v,r=heapq.heappop(pq)
        if v!=dist[r]: continue
        for g in gens:
            nr=(r+g)%m; nv=v+g
            if nv<dist[nr]: dist[nr]=nv; heapq.heappush(pq,(nv,nr))
    return dist

def analyze(K,tau,rho,Delta):
    m=tau+rho; c=4*m-rho
    if 3*max(Delta) >= 10**6: pass
    dist=apery(m,Delta)
    if max(dist)-m != c-1: return None
    X=[dist[r] for r in range(m)]
    def level(x): return (x+rho)//m
    Xlev=[[x for x in X if x>0 and level(x)==j] for j in range(5)]
    if len(Xlev[1])!=K: return None
    X1=set(Xlev[1]); X2=set(Xlev[2]); X3=set(Xlev[3]); X4=set(Xlev[4])
    # primitives in S below c (any naive factorization check)
    S=set(x for x in range(c+m+1) if x>=dist[x%m])
    P=[]
    for x in sorted(S):
        if x==0: continue
        isprim=True
        for y in P:
            if x-y in S: isprim=False; break
        if isprim: P.append(x)
    P4=set(p for p in P if level(p)==4)
    alpha2=len(X2); alpha3=len(X3); alpha4=len(X4-P4); p4=len(P4)
    if m != K+1+alpha2+alpha3+alpha4 or p4!=0: return None
    def sumset(A,t):
        cur={0}
        for _ in range(t):
            cur={a+b for a in cur for b in A}
        return cur
    two=sumset(X1,2); three=sumset(X1,3)
    U=len(X3 & two); V=len(X3 & three); o=len(X3 & two & three)
    W=len(X4 & three)
    if alpha3 != U+V-o: return None
    if alpha2+U != comb(K+1,2): return None
    de=390+16*alpha2+6*alpha3-4*alpha4
    return dict(m=m,rho=rho,tau=tau,c=c,alpha2=alpha2,alpha3=alpha3,alpha4=alpha4,
                U=U,V=V,W=W,o=o,de=de,Delta=list(Delta))

def find_controls(K, target, seed=1):
    random.seed(seed)
    res=[]
    for trial in range(200000):
        tau=random.randint(K+3, 3*K+25)
        Delta=sorted(random.sample(range(1,tau),K))
        ps=[Delta[i]+Delta[j] for i in range(K) for j in range(i,K)]
        if len(set(ps))!=len(ps) or any(s in Delta for s in ps): continue
        # quick necessary: no pair/triple sum equals tau-1
        D2={s for s in ps if s<tau}
        D3={Delta[i]+Delta[j]+Delta[l] for i in range(K) for j in range(i,K) for l in range(j,K)}
        if tau-1 in set(Delta) or tau-1 in D2 or tau-1 in D3: continue
        # rho likely determined by m=K+1+a2+a3+a4; try rho range
        for rho in range(0, min(30, 3*K+10)):
            r=analyze(K,tau,rho,Delta)
            if r is not None:
                res.append(r); break
        if len(res)>=target: break
    return res

if __name__=='__main__':
    out=[]
    for K,target in [(4,6),(5,6),(6,4),(7,2)]:
        ctrls=find_controls(K,target,seed=K)
        print('K',K,'found',len(ctrls))
        out.extend(ctrls)
    posdir=os.path.join(PKG,'data/pos'); os.makedirs(posdir,exist_ok=True)
    allok=True
    for idx,r in enumerate(out):
        K=len(r['Delta']); a2,a3,a4,rho=r['alpha2'],r['alpha3'],r['alpha4'],r['rho']; de=r['de']
        fn=os.path.join(posdir,f'ctrl_{idx}.txt')
        with open(fn,'w') as f:
            f.write(f"{a2} {a3} {a4} {rho} 0 forced {r['U']} {r['V']} {r['W']}\n")
        args_f=[FAST,str(K),str(a2),str(a3),str(a4),str(de),str(rho),str(rho),'0','1','0','-1',fn]
        args_i=[INH,str(K),str(a2),str(a3),str(a4),str(de),str(rho),str(rho),'0','1','0','-1',fn]
        of=subprocess.run(args_f,capture_output=True,text=True).stdout
        oi=subprocess.run(args_i,capture_output=True,text=True).stdout
        # extract found from CASE lines
        def getf(out):
            for line in out.split('\n'):
                if line.startswith('CASE'):
                    p=dict(x.split('=') for x in line.split() if '=' in x and not x.startswith('D='))
                    return int(p['found']), int(p['leaves']), int(p['nodes'])
            return None
        ff=getf(of); fi=getf(oi)
        ok = ff is not None and ff[0]>=1 and fi is not None and fi[0]>=1
        print(idx,'K',K,'sig',(a2,a3,a4),'rho',rho,'Delta',r['Delta'],'fast',ff,'inh',fi,'OK' if ok else 'FAIL')
        if not ok: allok=False
    print('ALL OK' if allok else 'FAILURES')

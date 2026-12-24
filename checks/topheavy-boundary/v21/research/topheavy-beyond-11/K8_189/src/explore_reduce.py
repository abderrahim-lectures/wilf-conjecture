#!/usr/bin/env python3
import os
from math import comb
from collections import defaultdict, Counter
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..','..','..','..'))
M = os.path.join(ROOT, '.ultramath/smxy17cya/m5')
WD = os.path.join(M, 'work')
WO = os.path.join(ROOT, '.ultramath/smxxp4gfx/m5/outputs')
K=8; MAXA=comb(K+1,2); R=3*(K+1)*K+comb(K+1,3); DMAX=comb(K+1,3)-1; C3TOT=comb(K+2,3)
# d3 tables
D3={}
for m in range(1,6):
    for line in open(os.path.join(WD,f'd3_m{m}_60.txt')):
        mm,L,v=map(int,line.split()); D3[(mm,L)]=v
for line in open(os.path.join(WD,'d3_m6.txt')):
    mm,L,v=map(int,line.split()); D3[(mm,L)]=v
for line in open(os.path.join(WD,'d3_m6_27_60.txt')):
    p=line.replace('=',' ').split(); D3[(int(p[1]),int(p[3]))]=D3.get((int(p[1]),int(p[3])),0) if False else D3.get((int(p[1]),int(p[3])),None)
# careful: original file format L=27 D3_6=27 -> replace gives ['L','27','D3_6','27']
D3={}
for m in range(1,6):
    for line in open(os.path.join(WD,f'd3_m{m}_60.txt')):
        mm,L,v=map(int,line.split()); D3[(mm,L)]=v
for line in open(os.path.join(WD,'d3_m6.txt')):
    mm,L,v=map(int,line.split()); D3[(mm,L)]=v
for line in open(os.path.join(WD,'d3_m6_27_60.txt')):
    p=line.split(); L=int(p[0].split('=')[1]); v=int(p[1].split('=')[1]); D3[(6,L)]=v
def d3ub(m,L):
    if L<=0 or m<=0: return 0
    if m>L: m=L
    if m<=6:
        if (m,L) in D3: return D3[(m,L)]
        if m<=4: return {1:1,2:4,3:10,4:20}[m]
    return min(comb(m+2,3),L)
# sols
sols=defaultdict(set); rawcnt=Counter()
for line in open(os.path.join(WD,'sols_k8.txt')):
    p=line.split()
    if not p or p[0]!='SOL': continue
    K0,a,a3,a4,de,U,V,W,o,r,q0,z,q,S2,S3=map(int,p[1:])
    sols[(a,a3,a4)].add((a+U,V,W)); rawcnt[(a,a3,a4)]+=1
wit=[l.split() for l in open(os.path.join(WO,'k8_witnesses_canonical.txt')) if l.strip()]
witsigs=sorted(tuple(map(int,s[1].strip('()').split(','))) for s in wit)
s189=set(witsigs)
def sigdef(sig): a,a3,a4=sig; return R+(2*K-2)*a+(K-3)*a3-4*a4
def d3_bound(a,g,V,tau,rho):
    mup=max(0,K-a-(MAXA-g)); T=2*tau+rho; b0=(2*tau)//3+1; L=T-3*b0
    return C3TOT - comb(mup+2,3) - V + d3ub(mup,max(0,L))
def range_bound(a,g,tau,rho):
    A=a+(MAXA-g); e1=(tau+1)//2 if A==0 else max(1,K+1-A)
    T=2*(tau+rho)-rho
    lo=max(tau,3*e1); hi=min(T-1,3*tau-6)
    return max(0,hi-lo+1)
raw=0; s1=0; s1sigs=set(); cases=0; csigs=set(); p4cnt=Counter(); sig_p4={}
maxallow=0; total_allow=0; allow_by_p4=Counter()
surv_p4ge1=[]
for sig in witsigs:
    a,a3,a4=sig; de=sigdef(sig); rmax=DMAX-de; Lm4=3*K+2*a+a3; pmax=rmax//Lm4
    ts=sorted(sols[sig])
    for p4 in range(pmax+1):
        m0=K+1+a+a3+a4+p4
        for rho in range(rmax-p4*Lm4+1):
            raw+=1; tau=m0-rho
            s1ok=False; kept=[]
            for g,V,W in ts:
                if V>=1 and W>d3_bound(a,g,V,tau,rho): continue
                s1ok=True
                if W>range_bound(a,g,tau,rho): continue
                kept.append((g,V,W))
            if s1ok: s1+=1; s1sigs.add(sig)
            if kept:
                cases+=1; csigs.add(sig); p4cnt[p4]+=1; total_allow+=len(kept); maxallow=max(maxallow,len(kept)); allow_by_p4[p4]+=len(kept)
                sig_p4.setdefault(sig,set()).add(p4)
                if p4>=1: surv_p4ge1.append((sig,rho,p4,len(kept),de,rmax))
print("raw cases",raw,"stage1",s1,"sigs",len(s1sigs),"reduced cases",cases,"sigs",len(csigs))
print("p4 dist of reduced cases",dict(p4cnt))
print("allow total",total_allow,"max",maxallow,"by p4",dict(allow_by_p4))
print("num sigs with p4>=1:", sum(1 for v in sig_p4.values() if 1 in v)); print("p4>=1 sigs:", sorted((s,de,rmax,sorted(v)) for s,v in sig_p4.items() if 1 in v)) if False else None
print("num p4>=1 cases",len(surv_p4ge1))
print("sample p4ge1",surv_p4ge1[:20])
# cases per sig distribution
per=Counter()
for sig in witsigs:
    pass
p4ge1sigs=sorted((s,sigdef(s),DMAX-sigdef(s)) for s in s189 if 1 in sig_p4.get(s,set()))
print("p4>=1 sigs:",p4ge1sigs)
# recompute per-sig case counts & case list info
per_sig=Counter()
for sig in witsigs:
    a,a3,a4=sig; de=sigdef(sig); rmax=DMAX-de; Lm4=3*K+2*a+a3; pmax=rmax//Lm4
    ts=sorted(sols[sig])
    for p4 in range(pmax+1):
        m0=K+1+a+a3+a4+p4
        for rho in range(rmax-p4*Lm4+1):
            tau=m0-rho; kept=[]
            for g,V,W in ts:
                if V>=1 and W>d3_bound(a,g,V,tau,rho): continue
                if W>range_bound(a,g,tau,rho): continue
                kept.append((g,V,W))
            if kept: per_sig[sig]+=1
print("sigs with cases:",len(per_sig),"zero-case sigs:",len(s189)-len(per_sig))
print("top case counts:", per_sig.most_common(15))
print("18 killed sigs:", sorted(s189-set(per_sig)))
print("p4=1 cases detail:")
for sig in witsigs:
    a,a3,a4=sig; de=sigdef(sig); rmax=DMAX-de; Lm4=3*K+2*a+a3
    if rmax//Lm4>=1:
        ts=sorted(sols[sig])
        for p4 in range(1,rmax//Lm4+1):
            m0=K+1+a+a3+a4+p4
            for rho in range(rmax-p4*Lm4+1):
                tau=m0-rho; kept=[(g,V,W) for g,V,W in ts if not(V>=1 and W>d3_bound(a,g,V,tau,rho)) and not(W>range_bound(a,g,tau,rho))]
                if kept: print(" ",sig,"de",de,"rho",rho,"p4",p4,"m0",m0,"tau",tau,"kept",len(kept),kept)

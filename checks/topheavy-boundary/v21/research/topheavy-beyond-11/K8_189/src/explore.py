#!/usr/bin/env python3
import os, hashlib
from math import comb
from collections import defaultdict, Counter
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..','..','..','..'))
M = os.path.join(ROOT, '.ultramath/smxy17cya/m5')
WD = os.path.join(M, "work")
O = os.path.join(M, 'outputs')
WO = os.path.join(ROOT, '.ultramath/smxxp4gfx/m5/outputs')
K=8; k=K+1
MAXA=comb(k,2); R=3*k*(k-1)+comb(k,3); DMAX=comb(k,3)-1; Ckp2=comb(K+2,3)
print("K=8 constants: MAXA",MAXA,"R",R,"DMAX",DMAX,"C3tot",Ckp2)
sols=defaultdict(list); by=defaultdict(set); nsol=0
for line in open(os.path.join(WD,'sols_k8.txt')):
    p=line.split()
    if not p or p[0]!='SOL': continue
    v=list(map(int,p[1:])); assert len(v)==15 and v[0]==8
    K0,a,a3,a4,de,U,V,W,o,r,q0,z,q,S2,S3=v
    assert de==R+(2*K-2)*a+(K-3)*a3-4*a4
    sols[(a,a3,a4)].append((U,V,W,o,r,q0,z,q,S2,S3))
    by[(a,a3,a4)].add((U,V,W)); nsol+=1
print("solutions",nsol,"sigs",len(sols))
nonforced224=[tuple(map(int,l.split()[:3])) for l in open(os.path.join(WD,'k8_nonforced224.txt')) if l.strip()]
rem35=[tuple(map(int,l.split())) for l in open(os.path.join(WD,'k8_remaining35_valid.txt')) if l.strip()]
wit=[l.split() for l in open(os.path.join(WO,'k8_witnesses_canonical.txt')) if l.strip()]
witsigs=[tuple(map(int,s[1].strip('()').split(','))) for s in wit]
assert len(witsigs)==189 and len(set(witsigs))==189
s224=set(nonforced224); s35=set(rem35); s189=set(witsigs)
assert len(s224)==224 and len(s35)==35 and s35<=s224 and len(s189)==189 and s189<=s224
assert s189==s224-s35, (len(s189-(s224-s35)), len((s224-s35)-s189))
print("189 = nonforced224 minus 35 exactly: OK")
forced=set(); nf=set()
for sig,L in sols.items():
    a=sig[0]
    if all(a+U==MAXA and V>=1 for (U,V,W,*_) in L): forced.add(sig)
    else: nf.add(sig)
print("forced",len(forced),"nonforced",len(nf))
assert nf==s224
defect={}; dist=Counter(); pmaxCounter=Counter(); total_raw=0; rmax_sum=0
for sig in sorted(s189):
    a,a3,a4=sig
    de=R+(2*K-2)*a+(K-3)*a3-4*a4
    for (U,V,W,*_) in sols[sig]:
        pass
    defect[sig]=de
    rmax=DMAX-de; Lm4=3*K+2*a+a3; pm=rmax//Lm4
    dist[de]+=1; pmaxCounter[pm]+=1; total_raw+=rmax+1; rmax_sum+=rmax
print("defect min/max", min(dist), max(dist), "count", len(dist))
print("rmax sum", rmax_sum, "raw rho cases", total_raw)
print("pmax dist", dict(pmaxCounter))
print("top rmax:", sorted(((DMAX-defect[s], s) for s in s189), reverse=True)[:10])
tc=[len(by[s]) for s in s189]
print("tuples per sig min/max/avg", min(tc), max(tc), sum(tc)/len(tc))
print("g ranges:", Counter((min(s[0]+U for (U,V,W) in by[s]), max(s[0]+U for (U,V,W) in by[s])) for s in s189))

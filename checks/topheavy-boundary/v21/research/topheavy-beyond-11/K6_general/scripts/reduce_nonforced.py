#!/usr/bin/env python3
"""Exact nonforced-signature reduction for concentrated depth-4 auxiliary data.
Generalizes the K=9 D6 reduction (beyond-7/D6): raw W<0 cases, D3gen filter
(Lemmas 1-2 generalized), triple-range filter (Lemma 3 generalized).
Exact Python integers only (math.comb). Validated at K=9 against D6 counts.
Usage: reduce_nonforced.py K [--d3 exact|trivial] [--datadir data] [--write] [--json out.json]
"""
import sys, os, json
from math import comb
from collections import defaultdict

def load_d3(datadir):
    D={}
    for m in range(1,7):
        fn=os.path.join(datadir,'d3', f'd3_m{m}_60.txt' if m<=5 else 'd3_m6.txt')
        for line in open(fn):
            mm,L,v=map(int,line.split())
            assert mm==m
            D[(m,L)]=v
    fn=os.path.join(datadir,'d3','d3_m6_27_60.txt')
    for line in open(fn):
        s=line.strip()
        if not s: continue
        if s[0]=='L':
            parts=s.split()
            L=int(parts[0].split('=')[1]); v=int(parts[1].split('=')[1])
            D[(6,L)]=v
    return D

def main():
    if len(sys.argv)<2:
        print('usage: reduce_nonforced.py K [--d3 exact|trivial] [--datadir data] [--write] [--json out]')
        return 1
    K=int(sys.argv[1]); args=sys.argv[2:]
    d3mode='exact'; datadir='data'; write=False; jsonout=None
    i=0
    while i<len(args):
        if args[i]=='--d3': d3mode=args[i+1]; i+=2
        elif args[i]=='--datadir': datadir=args[i+1]; i+=2
        elif args[i]=='--write': write=True; i+=1
        elif args[i]=='--json': jsonout=args[i+1]; i+=2
        else: raise SystemExit('bad arg '+args[i])
    k=K+1; MAXA=comb(k,2); R=3*k*(k-1)+comb(k,3); DMAX=comb(k,3)-1; Ckp2=comb(K+2,3)
    D3=load_d3(datadir)
    def d3ub(m,L):
        if L<=0 or m<=0: return 0
        if m>L: m=L
        if d3mode=='exact' and m<=6:
            if (m,L) in D3: return D3[(m,L)]
            if m<=4: return [0,1,4,10,20][m]
        return min(comb(m+2,3), L)
    sigs={}
    for line in open(os.path.join(datadir,f'k{K}_signatures_all.txt')):
        p=line.split(); a,a3,a4=map(int,p[:3])
        d={x.split('=')[0]:int(x.split('=')[1]) for x in p[3:]}
        sigs[(a,a3,a4)]=d
    forced=set(tuple(map(int,l.split())) for l in open(os.path.join(datadir,f'k{K}_forced.txt')))
    # consistency: forced iff allA2Umax=1 and minV>=1
    pred=set(s for s,d in sigs.items() if d['allA2Umax']==1 and d['minV']>=1)
    assert forced==pred, 'forced mismatch'
    tups=defaultdict(list)
    last=None; nlines=0
    for line in open(os.path.join(datadir,f'k{K}_all_tuples.txt')):
        a,a3,a4,g,V,W=map(int,line.split()); nlines+=1
        sig=(a,a3,a4); assert sig in sigs
        assert 0<=g<=MAXA and V>=0 and W>=0
        t=(g,V,W)
        if sig==last:
            assert t>tups[sig][-1], (K,sig,t,tups[sig][-1])
        tups[sig].append(t); last=sig
    # note: all_tuples sorted by sig then g,V,W; duplicates removed by analyzer
    raw_cases=0; raw_p4=defaultdict(int); raw_sigs=set()
    d3_cases=0; d3_p4=defaultdict(int); d3_sigs=set()
    r_cases=0; r_p4=defaultdict(int); r_sigs=set()
    # reduced storage for optional write
    red_cases=[]; red_allowed=defaultdict(list)
    for sig,d in sigs.items():
        if sig in forced: continue
        a,a3,a4=sig
        de=d['def']; rmax=DMAX-de; Lm4=3*K+2*a+a3; pm=rmax//Lm4
        ts=tups[sig]
        for p4 in range(pm+1):
            rhimax=rmax-p4*Lm4
            if rhimax<0: continue
            mbase=K+1+a+a3+a4+p4
            for rho in range(rhimax+1):
                raw_cases+=1; raw_p4[p4]+=1; raw_sigs.add(sig)
                m=mbase; tau=m-rho; T=2*m-rho
                b0=(2*tau)//3+1; L=T-3*b0
                good1=[]; good2=[]
                for g,V,W in ts:
                    if V>=1:
                        mup=K-a-(MAXA-g)
                        if mup<0: mup=0
                        Cm=comb(mup+2,3)
                        dd=d3ub(mup, max(0,L))
                        ok1 = (V+W <= Ckp2-Cm+dd)
                    else:
                        ok1 = True
                    if ok1:
                        good1.append((g,V,W))
                        A=a+(MAXA-g)
                        if A==0: e1min=(tau+1)//2
                        else:
                            e1min=K+1-A
                            if e1min<1: e1min=1
                        Rb=min(T-1,3*(tau-2))-max(tau,3*e1min)+1
                        if Rb<0: Rb=0
                        if W<=Rb: good2.append((g,V,W))
                if good1:
                    d3_cases+=1; d3_p4[p4]+=1; d3_sigs.add(sig)
                if good2:
                    r_cases+=1; r_p4[p4]+=1; r_sigs.add(sig)
                    if write:
                        red_cases.append((a,a3,a4,de,rho,p4,len(good2)))
                        key=(a,a3,a4,rho,p4)
                        red_allowed[key]=[(g-a,V,W) for g,V,W in good2]
    res=dict(K=K,d3mode=d3mode,nsigs=len(sigs),nforced=len(forced),nnonforced=len(sigs)-len(forced),
             distinct_all_tuples=nlines,
             raw=dict(sigs=len(raw_sigs),cases=raw_cases,p4={str(k):v for k,v in sorted(raw_p4.items())}),
             d3gen=dict(sigs=len(d3_sigs),cases=d3_cases,p4={str(k):v for k,v in sorted(d3_p4.items())}),
             range=dict(sigs=len(r_sigs),cases=r_cases,p4={str(k):v for k,v in sorted(r_p4.items())}),
             eliminated=dict(cases=raw_cases-r_cases,sigs=len(raw_sigs)-len(r_sigs),
                             d3_cases=raw_cases-d3_cases,d3_sigs=len(raw_sigs)-len(d3_sigs),
                             range_cases=d3_cases-r_cases,range_sigs=len(d3_sigs)-len(r_sigs)))
    print(json.dumps(res,indent=2))
    if jsonout:
        with open(jsonout,'w') as f: json.dump(res,f,indent=2,sort_keys=True)
    if write:
        p=os.path.join(datadir,f'k{K}_nonforced_cases_reduced.txt')
        with open(p,'w') as f:
            for a,a3,a4,de,rho,p4,cnt in red_cases:
                f.write(f"nonforced {a} {a3} {a4} {de} {rho} {p4} {cnt}\n")
        p2=os.path.join(datadir,f'k{K}_nonforced_allowed_reduced.txt')
        with open(p2,'w') as f:
            for key in sorted(red_allowed):
                a,a3,a4,rho,p4=key
                for U,V,W in red_allowed[key]:
                    f.write(f"{a} {a3} {a4} {rho} {p4} nonforced {U} {V} {W}\n")
    return 0
if __name__=='__main__':
    sys.exit(main())

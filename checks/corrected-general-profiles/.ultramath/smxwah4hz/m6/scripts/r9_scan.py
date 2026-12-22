#!/usr/bin/env python3
import sys,time
from math import comb
from collections import defaultdict
sys.path.insert(0,'../../../research/graph-combinatorics')
from explore import gen_depth

def inv_fast(x,m,q=9):
    w=[0]+[i+m*x[i] for i in range(1,m)]
    c=max(w)-m+1; rho=q*m-c
    # primitive Apéry: d=w[i] is primitive iff no r,s in 1..m-1 with w[r]+w[s]<=d and r+s≡i mod m
    # compute all pair sums min for each residue
    prim=[True]*m
    # for each i, check pairs r,s with (r+s)%m==i and w[r]+w[s]<=w[i]
    for r in range(1,m):
        wr=w[r]
        for s in range(1,m):
            i=(r+s)%m
            if i==0: continue
            if wr+w[s]<=w[i]: prim[i]=False
    # note r+s≡i; if r+s>=m, w_r+w_s ≡ i mod m and could be <=w_i only if w_i >= that; correct criterion
    n=1  # m
    p=[0]*(q+1); p[1]=1  # m in I_1
    alpha=[0]*(q+1); alpha[0]=1
    for i in range(1,m):
        j=(w[i]+rho)//m
        if prim[i]:
            if w[i]<c: n+=1
            if j<=q: p[j]+=1
        if j<=q-1: alpha[j]+=1
        elif j==q:
            if not prim[i]: alpha[q]+=1
    C=sum(alpha[:q])
    R=(n-1)*C - q*alpha[q] + comb(n+q-3,q-1)
    return n, p, alpha, R, rho, c, alpha[q], C

if __name__=='__main__':
    ms=[int(a) for a in sys.argv[1:]] or [8]
    for m in ms:
        t0=time.time(); xs=gen_depth(m,9)
        cnt=0; mins={}; minprof={}
        for x in xs:
            n,p,al,R,rho,c,aq,C=inv_fast(x,m,9)
            if p[8]!=0: continue
            cnt+=1
            if n not in mins or R<mins[n][0]: mins[n]=(R,x,rho,c,aq,C)
            prof=tuple(p[1:8])
            key=(n,prof)
            if key not in minprof or R<minprof[key][0]: minprof[key]=(R,rho,x)
        print('m',m,'p8=0',cnt,'time',round(time.time()-t0,1))
        for n in sorted(mins): print('  n',n,'minR',mins[n][0],'rho',mins[n][2],'c',mins[n][3],'aq',mins[n][4],'C',mins[n][5],'x',mins[n][1])
        neg=[(k,v) for k,v in minprof.items() if v[0]<0]
        neg.sort(key=lambda kv:kv[1][0])
        print('  profiles negR:',len(neg))
        for k,v in neg[:15]: print('   ',k,v)

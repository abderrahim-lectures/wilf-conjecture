#!/usr/bin/env python3
# Enumerate actual numerical semigroups via Kunz vectors (m<=5,k<=6) and write
# signature rows for positive-control differential tests of the search.
import itertools, os
from math import ceil
os.makedirs('work/positive', exist_ok=True)
files={q:open(f'work/positive/rows_q{q}.txt','w') for q in range(2,7)}
cnt=0
for m in range(2,6):
    for ks in itertools.product(range(1,7), repeat=m-1):
        k=[0]+list(ks)
        ok=True
        for i in range(1,m):
            for j in range(i,m):
                s=i+j
                if s<m:
                    if k[i]+k[j] < k[s]: ok=False
                elif s>m:
                    if k[i]+k[j]+1 < k[s-m]: ok=False
                else:
                    if k[i]+k[j] < 1: ok=False
                if not ok: break
            if not ok: break
        if not ok: continue
        w=[0]*m
        for i in range(1,m): w[i]=i+m*k[i]
        c=max(w)-m+1
        q=(c+m-1)//m
        if q<2 or q>6: continue
        rho=q*m-c
        lev=[0]*m
        for i in range(1,m): lev[i]=(w[i]+rho)//m
        prim=[0]*m
        for i in range(1,m):
            p=True
            for j in range(1,m):
                for l in range(1,m):
                    if w[j]+w[l]==w[i]: p=False; break
                if not p: break
            prim[i]=1 if p else 0
        al=[0]*(q+1); pj=[0]*(q+1)
        for i in range(1,m):
            L=lev[i]
            if 1<=L<=q-1: al[L]+=1
            if prim[i] and 1<=L<=q-1: pj[L]+=1
            if prim[i] and L==q: pj[q]+=1
        aq=sum(1 for i in range(1,m) if lev[i]==q and not prim[i])
        pq=sum(1 for i in range(1,m) if lev[i]==q and prim[i])
        n=sum(pj[1:q])
        L=q+sum((q-j)*al[j] for j in range(1,q))
        H=1+sum(al[1:q]); D=H-n
        delta=sum((q-1-j)*al[j] for j in range(1,q-1))
        row=[L]+al[1:q]+pj[2:q]+[n,D,delta,aq,pq,m,1+pq,rho,0,0]
        if len(row)>=2*q+6:
            files[q].write(' '.join(map(str,row))+'\n'); cnt+=1
for f in files.values(): f.close()
print('positive semigroups written',cnt)

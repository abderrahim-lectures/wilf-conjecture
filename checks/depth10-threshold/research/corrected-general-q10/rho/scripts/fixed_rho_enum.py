#!/usr/bin/env python3
"""Enumerate Kunz vectors with fixed m,q,rho (small rho) efficiently.
Kunz: w_i = i + m*k_i, k_i>=1.
c=max w_i - m +1, q=ceil(c/m), rho=q*m-c.
Given m,q,rho: max w_i = c+m-1 = (q+1)*m - rho - 1 =: M.
Residue r0 = M mod m = (m-1-rho) mod m must have k_{r0} = (M-r0)/m.
All other w_i < M (or <= M but inequality strict? max w=M at some residue; w_i distinct residues so unique max; others w_i<=M-1)."""
import sys
from math import comb

def gen_fixed(m,q,rho):
    M=(q+1)*m-rho-1
    r0=M % m
    kmax=(M-r0)//m  # = q or q-1 etc
    # bounds per residue i in 1..m-1
    k= [0]*m
    lo=[0]*m; hi=[0]*m
    for i in range(1,m):
        # w_i=i+m*k_i <= M  (and < M unless i=r0)
        maxw = M if i==r0 else M-1
        hi[i]=(maxw-i)//m
        lo[i]=1
        if i==r0:
            lo[i]=hi[i]=kmax
    if any(lo[i]>hi[i] for i in range(1,m)): return
    def rec(i):
        if i==m:
            # build invariants
            w=[0]+[j+m*k[j] for j in range(1,m)]
            c=max(w)-m+1
            qq=-(-c//m); rr=qq*m-c
            assert (qq,rr)==(q,rho), (qq,rr)
            yield tuple(k); return
        for v in range(lo[i],hi[i]+1):
            k[i]=v
            ok=True
            for a in range(1,i//2+1):
                if k[a]+k[i-a]<v: ok=False; break
            if ok:
                for a in range(1,i+1):
                    if a+i>=m and k[a]+k[i]+1<k[a+i-m]: ok=False; break
            if ok:
                yield from rec(i+1)
        k[i]=0
    yield from rec(1)

def invariants(x,m):
    w=[0]+[i+m*x[i] for i in range(1,m)]
    c=max(w)-m+1; q=-(-c//m); rho=q*m-c
    lim=c+m
    inS=bytearray(lim)
    for s in range(lim): inS[s]=1 if s>=w[s%m] else 0
    P=[]; Dq=0
    lo,hi=q*m-rho,(q+1)*m-rho
    for s in range(m,lim):
        if not inS[s]: continue
        dec=False
        for a in range(m,s//2+1):
            if inS[a] and inS[s-a]: dec=True; break
        if dec:
            if lo<=s<hi: Dq+=1
        else: P.append(s)
    L=sum(inS[:c]); n=sum(1 for p in P if p<c)
    W0=n*L-q*Dq+rho
    return dict(m=m,c=c,q=q,rho=rho,n=n,L=L,W0=W0,Dq=Dq,phi=n*n-comb(n+q-2,q-1))

if __name__=='__main__':
    mmax=int(sys.argv[1]); qmax=int(sys.argv[2])
    cnt=0; fails=[]; minrho=99
    for m in range(3,mmax+1):
        for q in range(4,qmax+1):
            if q>=m*2: pass
            for x in gen_fixed(m,q,1):
                cnt+=1
                z=invariants(x,m)
                W0=z['W0']; phi=z['phi']; rho=1
                if W0>=phi and W0-rho<phi:
                    fails.append((m,q,x,z)); print('FOUND rho1',m,q,x,z,flush=True)
        print('done m',m,'cnt',cnt,'fails',len(fails),flush=True)
    print('TOTAL',cnt,'FAILS',len(fails))

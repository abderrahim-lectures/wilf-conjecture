#!/usr/bin/env python3
"""Exact rational verification of the 8064 dual certificates for q=7,
n=6,7, p_6=0, general-profile LP relaxation."""
from fractions import Fraction as F
from math import comb
from itertools import combinations_with_replacement
import json, sys, time

def ffloor(x): return x.numerator//x.denominator
def fceil(x): return -((-x.numerator)//x.denominator)

def build_lp(q,p,alpha,lam):
    n=sum(p); Lp=sum((j-1)*p[j-1] for j in range(1,q-1))
    bcounts={1:p[0]-1}
    for j in range(2,q-1): bcounts[j]=p[j-1] if j-1<len(p) else 0
    levels=[j for j in range(1,q-1) if bcounts.get(j,0)>0]
    types=[]
    for r in range(2,q+1):
        for cl in combinations_with_replacement(levels,r):
            counts={}
            for u in cl: counts[u]=counts.get(u,0)+1
            cnt=1
            for u,k in counts.items(): cnt*=comb(bcounts[u]+k-1,k)
            if cnt<=0: continue
            n1=counts.get(1,0); S=sum(cl)
            tmin=ffloor(F(S)+(n1-r+1)*alpha)
            tmax=fceil(F(S+r)-(r-1)*alpha)-1
            lo=max(r,tmin,2); hi=min(q,tmax)
            if lo<=hi: types.append((r,dict(counts),cnt,S,lo,hi))
    vars=[]
    for ti,T in enumerate(types):
        for j in range(T[4],T[5]+1): vars.append((ti,j))
    N=len(vars)
    Phi=-comb(n,3)-sum(comb(n+r-2,r) for r in range(4,q))
    const=F(n*(n-1)*(q-1)-Phi)+lam*n-n*Lp
    c=[F(n*(q-j)-q if j<=q-1 else -q)+lam for (ti,j) in vars]
    A=[];b=[]
    for ti,T in enumerate(types):
        row=[F(0)]*N
        for k,(tt,j) in enumerate(vars):
            if tt==ti: row[k]=F(1)
        A.append(row); b.append(F(T[2]))
    for r in range(2,q+1):
        row=[F(0)]*N
        for k,(ti,j) in enumerate(vars):
            if types[ti][0]==r: row[k]=F(1)
        A.append(row); b.append(F(comb(n+r-2,r)))
    pfull=[0]*(q+1)
    for j in range(1,q-1): pfull[j]=p[j-1]
    def h1(w): return sum(pfull[j] for j in range(1,min(w,q-1)+1))-1
    def hrow(w,r):
        row=[F(0)]*N
        for k,(ti,j) in enumerate(vars):
            if types[ti][0]==r and r<=j<=min(q,r+w-1): row[k]+=1
        return row
    for w in range(1,q+1):
        H1=h1(w)
        for r in range(2,q+1):
            lhs=hrow(w,r)
            if r==2:
                A.append([r*x for x in lhs]); b.append(F((H1+r-1)*H1))
            else:
                prev=hrow(w,r-1)
                A.append([r*lhs[k]-(H1+r-1)*prev[k] for k in range(N)])
                b.append(F(0))
    return const,c,A,b


def main(path='research/general-profiles/q7_n67_lp_certs.json'):
    certs=json.load(open(path)); t0=time.time(); minmargin=None
    for cert in certs:
        n=cert['n']; p=tuple(cert['p']); a=F(cert['a']); al=F(cert['al']); lam=a
        const,c,A,B=build_lp(7,p,al,lam)
        M=len(B); N=len(c)
        y=[F(0)]*M
        for i,num,den in cert['y']:
            assert 0<=i<M; y[i]=F(num,den)
        assert all(yi<=0 for yi in y)
        for k in range(N):
            lhs=sum((y[i]*A[i][k] for i in range(M)),F(0))
            assert lhs<=c[k]
        dual=sum((y[i]*B[i] for i in range(M)),F(0))
        lower=const+dual
        assert lower==F(cert['lower_num'],cert['lower_den'])
        extra=F(cert['extra_n'],cert['extra_d'])
        margin=lower+extra+1
        assert margin>0,(n,p,cert['typ'],cert['a'],lower,extra)
        if minmargin is None or margin<minmargin[0]:
            minmargin=(margin,n,p,cert['typ'],cert['a'],lower,extra)
    print('EXACT VERIFICATION PASSED:',len(certs),'certificates; min(lower+extra+1) =',minmargin,'; time %.2fs'%(time.time()-t0))

if __name__=='__main__':
    main(sys.argv[1] if len(sys.argv)>1 else 'research/general-profiles/q7_n67_lp_certs.json')

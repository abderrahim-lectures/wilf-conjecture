#!/usr/bin/env python3
"""Exact enumeration of type I signatures with n=5, q=4..8, capacity/truncation filters."""
from math import comb
from collections import Counter
from carry_cap import carry_capacity

def Phi(q,n): return n*n - comb(n+q-2,q-1)

def gen_profiles(q,n):
    def comps(k,rem,first=False):
        if k==1:
            if not first or rem>=1: yield (rem,)
            return
        start=1 if first else 0
        for v in range(start,rem+1):
            for rest in comps(k-1,rem-v,False):
                yield (v,)+rest
    return list(comps(q-1,n,True))

def enum_typeI_n5(q, Pmax=30):
    n=5
    sols=[]
    phibound = -Phi(q,n) if q<=8 else comb(n+q-1,q-1)-n*n
    for ps in gen_profiles(q,n):
        low=[ps[0]-1]+list(ps[1:])
        maxL=phibound+q
        minL=max(18,3*q)
        alphas=[0]*(q-1)
        def rec(i, curL):
            if i==q-1:
                H=1+sum(alphas)
                delta=sum((q-1-(lev))*alphas[lev-1] for lev in range(1,q-1))
                LT=(q-1)+delta
                L=H+LT
                if L!=curL or L<minL: return
                Pmax_here=min(Pmax, phibound//(L-q))
                if Pmax_here<1: return
                for P in range(1,Pmax_here+1):
                    C0=q*H+q*P-(5+P)*L-1
                    Alo=max(1, (-C0 + q-1)//q)
                    Ahi=(H+P-2-C0)//(q-1)
                    if Alo>Ahi: continue
                    for A in range(Alo,Ahi+1):
                        m=H+A+P; e=5+P; rho=q*m-e*L-1
                        if not(0<=rho<=m-2): continue
                        WT=(e+A)*LT-((q-1)*m-rho)
                        if WT<0: continue
                        nT=n-ps[q-2]; pT=ps[q-2]+P+A
                        W0T=WT-pT*delta
                        if (q-1>=4 and W0T < Phi(q-1,nT)) or (q-1<4 and W0T<0): continue
                        if 3*e>=m: continue
                        if 2*(m-e)*(L-1) < (n-1)*(e+1): continue
                        b={1:ps[0]-1}
                        for idx in range(1,q-1): b[idx+1]=ps[idx]
                        ok=True
                        for j in range(2,q):
                            if alphas[j-1]-ps[j-1] > carry_capacity(q,b,j,rho,m):
                                ok=False;break
                        if not ok: continue
                        if A > carry_capacity(q,b,q,rho,m): continue
                        sols.append(dict(q=q,ps=ps,al=tuple(alphas),A=A,P=P,H=H,delta=delta,LT=LT,L=L,m=m,e=e,rho=rho,WT=WT,W0T=W0T))
                return
            level=i+1; lo=low[i]; w=q-level
            maxa=(maxL-curL)//w if w>0 else 200
            for a in range(lo, min(maxa,150)+1):
                alphas[i]=a
                rec(i+1, curL+w*a)
            alphas[i]=0
        rec(0,q)
    return sols

if __name__=='__main__':
    for q in range(4,9):
        sols=enum_typeI_n5(q, Pmax=30)
        print('q',q,'sols',len(sols),'P',Counter(s['P'] for s in sols).most_common(5),'L',Counter(s['L'] for s in sols).most_common(5))
        for s in sols[:3]: print(' ',s)

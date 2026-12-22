#!/usr/bin/env python3
"""Exact verification from definitions of the q=8 profile-(1,2) strong-form counterexample."""
from math import comb
m=52; gens=[52,57,60]; c=369
rho=8*m-c
assert rho==47 and 0<=rho<m
# build S membership up to c+m-1 by DP using gens, plus all >=c
N=c+m+5
S=[False]*N; S[0]=True
for s in range(N):
    if S[s]:
        for g in gens:
            if s+g<N: S[s+g]=True
for s in range(c,N): S[s]=True
assert not S[c-1]
# verify conductor c: c-1 not S, all >=c S by construction
# primitives in S below c+m: s in S\{0} not sum of two positive S elements
# compute sums of positive S elements <c
pos=[s for s in range(1,c) if S[s]]
sums2=set()
for a in pos:
    for b in pos:
        if a+b<c+m: sums2.add(a+b)
P=[s for s in range(1,c+m) if S[s] and s not in sums2]
L=[s for s in range(c) if S[s]]
# Apéry set mod m: minimal S element each residue
W=[]
for r in range(m):
    w=next(x for x in range(r, c+m+1, m) if S[x])
    W.append(w)
X=[w for w in W if w>0]
Pset=set(P)
# levels
def lev(w): return (w+rho)//m
alpha=[0]*9; alpha[0]=1
for w in X:
    j=lev(w)
    if j<=7: alpha[j]+=1
    elif j==8 and w not in Pset: alpha[8]+=1
    elif j!=8: assert False,(w,j)
dq=sum(alpha)
Lformula=sum((8-i)*alpha[i] for i in range(8))
n=sum(1 for p in P if p<c)
W0=n*Lformula-8*dq+rho
phi8=sum(0 for _ in []) # compute
phi=-comb(n,3)-sum(comb(n+r-2,r) for r in range(4,8))
gap=W0-phi
strong=W0-rho-phi
W_wilf=len(P)*len(L)-c
print('m',m,'gens',gens,'c',c,'q',(c+m-1)//m,'rho',rho)
print('P cap L',[p for p in P if p<c])
print('profile',[sum(1 for p in P if lev(p)==j and p<c) for j in range(1,8)])
print('alpha',alpha,'dq',dq,'L',len(L),Lformula)
print('W0',W0,'Phi8(3)',phi,'unshifted gap G8',gap,'strong gap W0-rho-Phi',strong)
print('W(S)=e|L|-c =',W_wilf)
assert (c+m-1)//m==8 and rho==47
assert [p for p in P if p<c]==[52,57,60]
assert alpha==[1,0,2,3,4,5,6,7,8]
assert len(L)==85 and dq==36 and W0==14 and phi==-27
assert gap==41>0 and strong==-6<0
print('ALL EXACT CHECKS PASSED: W0>=Phi8 holds (gap 41), strong form W0-rho>=Phi8 FAILS by -6 at rho=47')

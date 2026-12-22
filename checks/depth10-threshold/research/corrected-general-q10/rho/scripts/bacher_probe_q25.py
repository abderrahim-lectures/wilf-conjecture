#!/usr/bin/env python3
"""Probe Bacher cell h=23,a/b=26/23,ell=8 (q=25), gap=50281, d=1 target x=6285."""
import bisect,time,sys
from math import comb
h=23; a=26; b=23; ap=9; bp=8; ell=8; q=25
Delta0=[0]+[24**j for j in range(0,6)]  # 0 plus 24^0..24^5 = 7 elements
d0=max(Delta0)
print('Delta0',Delta0,'d0',d0)
t0=time.time()
sums=[[] for _ in range(h)]  # i=0..h-1=22
def gen(start,left,s,arr):
    if left==0: arr.append(s); return
    for j in range(start,len(Delta0)): gen(j,left-1,s+Delta0[j],arr)
sums[0]=[0]
for i in range(1,h):
    arr=[]; gen(0,i,0,arr); arr.sort(); sums[i]=arr
print('built sumsets up to',h-1,'time',time.time()-t0,[len(x) for x in sums])
fl=[((h-i)*ap)//bp for i in range(h)]
# Phi_25(8)
Phi=ell*ell-comb(ell+q-2,q-1)
E0=Phi-50281  # from finder; verify formula later
print('Phi',Phi,'E0',E0,'gap',Phi-E0)

def xcalc(m,rho,L=1):
    if (26*m-rho-1)%23: return None
    maxG=(26*m-rho-1)//23
    d=L*d0
    if maxG<d: return None
    gamma1=maxG-d
    c=q*m-rho
    # concentration gamma1>=m+1, maxG<2m-rho, h*d<=m-1
    if gamma1 < m+1 or maxG >= 2*m-rho or h*d>m-1: return None
    x=0
    for i in range(h):
        Ti=c - i*gamma1 - fl[i]*m
        if Ti>0:
            bound=(Ti-1)//L
            x += bisect.bisect_right(sums[i],bound)
    return x

if __name__=='__main__':
    # probe ratios m/d0
    for ratio in [300,350,400,450,500,520,529,550,600]:
        m=ratio*d0
        # pick rho small satisfying congruence: rho ≡26m-1 mod23 in 0..22, plus rho<278
        r0=(26*m-1)%23
        rr=r0 if r0>0 else 23
        print('ratio',ratio,'rho',rr,'x',xcalc(m,rr),'m',m,flush=True)

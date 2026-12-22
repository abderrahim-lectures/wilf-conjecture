#!/usr/bin/env python3
"""Scan h-regular collision-free (mod check later) concentrated parameters
h=16,a/b=19/16,ell=10 with rho<278 and x in target range."""
import bisect,time,sys
Delta=[0]+[17**j for j in range(0,8)]
d=max(Delta); h=16; ap=13; bp=11; q=18; ell=10
sums=[[] for _ in range(17)]
def gen(start,left,s,arr):
    if left==0: arr.append(s); return
    for j in range(start,len(Delta)): gen(j,left-1,s+Delta[j],arr)
sums[0]=[0]
for i in range(1,17):
    arr=[]; gen(0,i,0,arr); arr.sort(); sums[i]=arr
fl=[((h-i)*ap)//bp for i in range(h)]
# Phi_18(10)
from math import comb
Phi=10*10-comb(26,17)

def calc(m,rho):
    # maxGamma=(19m-rho-1)/16 must integer
    if (19*m-rho-1)%16: return None
    maxG=(19*m-rho-1)//16
    gamma1=maxG-d
    c=q*m-rho
    # concentration: gamma1>=m+1, maxG<2m-rho
    if gamma1 < m+1: return None
    if maxG >= 2*m-rho: return None
    if h*d > m-1: return None
    # excess x
    x=0
    for i in range(h):
        Ti=c - i*gamma1 - fl[i]*m
        if Ti>0: x += bisect.bisect_left(sums[i],Ti)
    S=ell*x - (Phi-(-3142150))  # E0=-3142150; S=10x-17700
    # actually S=E0+ell*x-Phi = -3142150+10x+3124450 =10x-17700
    S=10*x-17700
    return x,S

t0=time.time(); found=[]; tested=0
# scan m = ratio*d + offset
for ratio in list(range(16,401)):
    base=ratio*d
    for off in range(0,200):
        m=base+off
        if m<=h*d: continue
        for j in range(18):
            # rho in [0,277] with rho ≡ 19m-1 mod16
            r0=(19*m-1)%16
            rho=r0+16*j
            if rho>=278: break
            res=calc(m,rho); tested+=1
            if res is None: continue
            x,S=res
            if 1<=-S<=rho and rho<278:
                found.append((rho,m,d, x,S))
                print('FOUND rho',rho,'m',m,'x',x,'S',S,flush=True)
        if found: break
    if found: break
print('tested',tested,'found',len(found),'time',time.time()-t0)
print(found[:20])

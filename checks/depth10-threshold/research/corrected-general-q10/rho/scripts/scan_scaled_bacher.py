#!/usr/bin/env python3
"""Scan scaled Delta (multiply by L) candidates with rho<278 and x in target."""
import bisect,time
Delta0=[0]+[17**j for j in range(0,8)]
d0=max(Delta0); h=16; ap=13; bp=11; q=18; ell=10
sums=[[] for _ in range(17)]
def gen(start,left,s,arr):
    if left==0: arr.append(s); return
    for j in range(start,len(Delta0)): gen(j,left-1,s+Delta0[j],arr)
sums[0]=[0]
for i in range(1,17):
    arr=[]; gen(0,i,0,arr); arr.sort(); sums[i]=arr
fl=[((h-i)*ap)//bp for i in range(h)]
def xcalc(m,rho,L):
    if (19*m-rho-1)%16: return None
    maxG=(19*m-rho-1)//16
    d=L*d0
    if maxG<d: return None
    gamma1=maxG-d
    c=q*m-rho
    if gamma1 < m+1 or maxG >= 2*m-rho or h*d>m-1: return None
    x=0
    for i in range(h):
        Ti=c - i*gamma1 - fl[i]*m
        if Ti>0:
            # count A0 with L*A0 < Ti => A0 <= (Ti-1)//L
            bound=(Ti-1)//L
            x += bisect.bisect_right(sums[i],bound)
    return x
m0=72218181625
# scan L and m ratio around L*m0
cands=[]
t0=time.time()
for L in range(1,2000,2):
    if L%16!=1: continue  # keep divisibility easy? allow others too but skip for speed
    # m near L*m0 ; x target near same ratio
    for off in range(-2000,2001):
        m=L*m0+off
        if h*L*d0>m-1: continue
        # rho values with congruence rho ≡19m-1 mod16, 0<=rho<278
        r0=(19*m-1)%16
        for j in range(18):
            rho=r0+16*j
            if rho>=278: break
            x=xcalc(m,rho,L)
            if x is None: continue
            S=ell*x-17700
            need=-S
            if 1<=need<=rho<278:
                cands.append((rho,m,L,x,S,need,off))
                print('CAND',cands[-1],flush=True)
                if len(cands)>=30: break
        if len(cands)>=30: break
    if len(cands)>=30: break
print('scanned time',time.time()-t0,'cands',len(cands))

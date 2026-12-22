#!/usr/bin/env python3
"""Compute Bacher excess x(delta) for h=16,a/b=19/16,ell=10 concentrated split families."""
from fractions import Fraction
from math import comb
import sys, time

h=16; a=19; b=16; ap=13; bp=11; ell=10; r=ell-1  # 9 offsets
# B_16 set Delta size 9 containing 0, max d: explicit
Delta=[0]+[17**j for j in range(1,8)]  # wait size? 0,1? need 9 elements: {0,1,17,...,17^7}
Delta=[0]+[17**j for j in range(0,8)]
print('Delta size',len(Delta),'max',max(Delta))
d=max(Delta)

def gen_sumsets(R):
    sums=[[] for _ in range(R+1)]
    sums[0]=[0]
    # generate multiset sums via combinations with repetition incremental
    for i in range(1,R+1):
        prev=sums[i-1]
        # add each delta to previous sums but dedupe? We need multisets of size i from Delta; all sums distinct (B_h).
        # enumerate recursively instead to be safe
        pass
    # recursive enumerate multisets size i
    res=[[] for _ in range(R+1)]
    cur=[]
    def rec(idx,rem,total):
        if idx==len(Delta)-1:
            res[sum([0]) if False else 0]
            return
    # simpler: iterative multiset sums maintaining sorted list with multiplicities using deltas
    # use dict? B_h means unique sums, so use list; generate by nondecreasing index
    for i in range(R+1):
        arr=[]
        def gen(start,left,s):
            if left==0:
                arr.append(s); return
            for j in range(start,len(Delta)):
                gen(j,left-1,s+Delta[j])
        gen(0,i,0)
        res[i]=arr
    return res

t0=time.time()
sums=gen_sumsets(h)  # include up to 16, but x sums i<=15
print('generated', [len(x) for x in sums[:17]], 'time',time.time()-t0)
# check distinct for i<=16? B_h says yes multiset sums distinct; trust/sort

def thresholds(m,delta):
    # gamma1=Lb+delta, Lb=(13m+5d+1)/11
    # require integer Lb? m=256d+27+176t gives Lb integer: 13m+5d+1 mod11
    Lb_num=13*m+5*d+1
    assert Lb_num%11==0, (m,d,Lb_num%11)
    gamma1=Lb_num//11 + delta
    c=h*(gamma1+d)+1-m
    q=-(-c//m); rho=q*m-c
    # theta(iγ1+A)=iγ1+A + floor((h-i)*ap/bp)*m - c
    # condition theta<0 -> A < c - iγ1 - floor((h-i)*ap/bp)*m = T_i
    Ts=[]
    for i in range(h):
        fl=((h-i)*ap)//bp
        Ts.append(c - i*gamma1 - fl*m)
    x=0
    for i in range(h):
        Ti=Ts[i]
        arr=sums[i]
        # count A < Ti
        # binary search
        import bisect
        if Ti<=0: continue
        x += bisect.bisect_left(arr, Ti) if arr==sorted(arr) else sum(1 for A in arr if A<Ti)
    return q,rho,x,Ts

# test for t values
for t in [0,1,2,10,100,1000,10**4,10**6]:
    m=256*d+27+176*t
    # delta 0 and delta t
    for delta in [0,t]:
        q,rho,x,Ts=thresholds(m,delta)
        print(f't={t} delta={delta} m={m} q={q} rho={rho} x={x} Ts[0]={Ts[0]} Ts[15]={Ts[15]}',flush=True)

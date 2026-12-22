#!/usr/bin/env python3
"""Search h-regular collision-free concentrated families with h=16,a/b=19/16,ell=10
for excess x in [1743,1769] and rho in [|S|,277] where S=10x-17700."""
import bisect,time,sys
sys.path.insert(0,'scripts')
# Build Delta and sumsets once
Delta=[0]+[17**j for j in range(0,8)]
d=max(Delta)
print('d',d)
t0=time.time()
sums=[[] for _ in range(17)]
def gen(start,left,s,arr):
    if left==0: arr.append(s); return
    for j in range(start,len(Delta)):
        gen(j,left-1,s+Delta[j],arr)
sums[0]=[0]
for i in range(1,17):
    arr=[]; gen(0,i,0,arr); arr.sort(); sums[i]=arr
print('sumsets built',time.time()-t0, [len(x) for x in sums])

h=16; ap=13; bp=11; q=18; ell=10
fl=[((h-i)*ap)//bp for i in range(h)]

def excess(m,gamma1):
    c=h*(gamma1+d)+1-m
    x=0
    for i in range(h):
        Ti=c - i*gamma1 - fl[i]*m
        if Ti>0:
            x += bisect.bisect_left(sums[i],Ti)
    return x,c

def valid_basic(m,gamma1):
    c=h*(gamma1+d)+1-m
    rho=q*m-c
    if not (0<=rho<m): return None
    # q check
    if -(-c//m)!=q: return None
    # concentration: gamma1>=m+1, maxGamma=gamma1+d <2m-rho
    if gamma1 < m+1: return None
    if gamma1+d >= 2*m-rho: return None
    # h-regular diameter
    if h*d > m-1: return None
    return rho,c

# For a given m, find gamma1 range that is valid and x in target
results=[]
for ratio_num in [16,17,18,19,20,22,24,26,28,30,32,36,40,48,56,64,80,96,128,160,192,224,256]:
    m=ratio_num*d + 1000  # add small
    # valid gamma1: c=16(gamma1+d)+1-m; q=18 requires 17m<c<=18m
    # 17m < 16(gamma1+d)+1-m <=18m -> 18m-1 <16(gamma1+d)+1 <=19m-1? let's just scan/binary
    # bounds from 18m <16(gamma1+d)+1 <=19m
    gmin=(18*m -16*d)//16 + 1
    gmax=(19*m -1 -16*d)//16
    # concentration also
    # x monotone; binary search for x>=1743 and x<=1769
    lo,hi=gmin,gmax
    # check endpoints
    def x_of(g):
        x,c=excess(m,g); return x
    if lo>hi: continue
    # find first g with x>=1743
    a,b=lo,hi
    while a<b:
        mid=(a+b)//2
        if x_of(mid)>=1743: b=mid
        else: a=mid+1
    g=a
    # scan small window around crossing
    for gg in range(max(lo,g-20), min(hi,g+200)+1):
        vb=valid_basic(m,gg)
        if vb is None: continue
        rho,c=vb
        x,c2=excess(m,gg)
        if 1743<=x<=1769:
            S=ell*x-17700
            need=-S
            if rho>=need:
                results.append((rho,m,gg,x,S,need))
                print('CAND m',m,'gamma1',gg,'x',x,'S',S,'rho',rho,'need',need,flush=True)
        # stop if x>1769
        if x>1769: break
    print('ratio',ratio_num,'done xrange',x_of(gmin),x_of(gmax),'found',len(results),flush=True)
print('RESULTS',len(results))
results.sort()
for r in results[:50]: print(r)

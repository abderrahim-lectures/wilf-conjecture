#!/usr/bin/env python3
import random, sys, time
from math import comb
sys.path.insert(0,'scripts')
from r9_scan import inv_fast

def valid_kunz(x,m):
    # x[1..m-1] in 1..9
    for i in range(1,m):
        xi=x[i]
        for j in range(1,m):
            s=i+j
            if s<m:
                if xi+x[j] < x[s]: return False
            elif s>m:
                if xi+x[j]+1 < x[s-m]: return False
            # s==m: x_i+x_j+1 >= x_0=0 trivial
    return True

def sample(m, steps=200, rng=None):
    rng=rng or random
    x=[0]+[9]*(m-1)
    for _ in range(steps):
        i=rng.randint(1,m-1)
        old=x[i]
        v=rng.randint(1,9)
        x[i]=v
        if not valid_kunz(x,m): x[i]=old
    return tuple(x)

if __name__=='__main__':
    mmax=int(sys.argv[1]) if len(sys.argv)>1 else 40
    trials=int(sys.argv[2]) if len(sys.argv)>2 else 500
    rng=random.Random(12345)
    mins={}
    for m in range(10,mmax+1):
        for t in range(trials):
            x=sample(m, steps=rng.randint(20,200), rng=rng)
            n,p,al,R,rho,c,aq,C=inv_fast(x,m,9)
            if p[8]!=0: continue
            if n<4: continue
            prof=tuple(p[1:8])
            key=(n,prof)
            if key not in mins or R<mins[key][0]: mins[key]=(R,m,x,rho,aq,C)
    items=sorted(mins.items(), key=lambda kv: kv[1][0])
    print('keys',len(items))
    for k,v in items[:25]: print(k,v)

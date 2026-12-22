#!/usr/bin/env python3
import sys, random, time, json
from singlelevel_check import evaluate

def search(q,b,u=2,N=2000,m=1000000,seed=1,arange=(0.001,0.25),drange=(0.0,0.6)):
    random.seed(seed)
    best=10**9; bp=None; valid=0; t0=time.time(); statuses={}
    for it in range(N):
        # log-uniform a/m
        lo,hi=arange
        a_ratio=lo*(hi/lo)**random.random() if lo>0 else random.random()*hi
        a=max(1,int(a_ratio*m))
        # sample deltas either uniform sorted in [0,drange*m] or mix
        D=max(1,int(drange[1]*m))
        # mix of scales
        scale=10**(-random.random()*1.5)
        ds=sorted(random.sample(range(0,max(b+1,int(D*scale)+1)),b))
        res,st=evaluate(q,u,m,a,ds)
        if res is None:
            key=st[0] if isinstance(st,tuple) else st
            statuses[key]=statuses.get(key,0)+1
            continue
        valid+=1
        W=res[0]
        if W<best:
            best=W; bp=(m,a,ds,res[1])
            print('NEW',q,b,best,bp,'it',it, flush=True)
    print('DONE',q,b,'N',N,'valid',valid,'best',best,bp,'statuses',statuses,'time',round(time.time()-t0,2), flush=True)
    return best,bp

if __name__=='__main__':
    q=int(sys.argv[1]); b=int(sys.argv[2]); N=int(sys.argv[3]) if len(sys.argv)>3 else 2000
    seed=int(sys.argv[4]) if len(sys.argv)>4 else 1
    search(q,b,2,N,1000000,seed)

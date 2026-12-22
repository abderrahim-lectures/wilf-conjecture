#!/usr/bin/env python3
"""Minimize the common-level chamber objective over level patterns and (x,y)."""
import itertools, numpy as np
from fractions import Fraction as F
from common_chamber import enum_cells, Fval

def count_vectors(b,r):
    if b==1:
        yield (r,); return
    for k in range(r+1):
        for rest in count_vectors(b-1,r-k):
            yield (k,)+rest

def batching(q,b,levels_list=None,verbose=True):
    if levels_list is None:
        levels_list=list(itertools.combinations_with_replacement(range(2,q),b))
    samples=list(enum_cells(q))
    # precompute floor((r-1)x+ry) for r=2..q-1
    Rs=list(range(2,q))
    floors={}
    for r in Rs:
        arr=[]
        for x,y in samples:
            v=(r-1)*x+r*y
            arr.append(v.numerator//v.denominator)
        floors[r]=arr
    # K dimension = sum_{r=2}^{q-1} number of possible base values? base=1+sum c(u-1) up to q
    # Use full (r,base) grid r 2..q-1, base 1..q
    K=(q-1)*(q)
    def idx(r,base): return (r-2)*q+(base-1)
    n=b+1
    # G[K, Ns]
    Ns=len(samples)
    G=np.zeros((K,Ns),dtype=np.int64)
    for r in Rs:
        fr=np.array(floors[r],dtype=np.int64)
        for base in range(1,q+1):
            j=base+fr
            valid=(j<=q)&(j>=2)
            vals=(n*(q-j)-q)
            G[idx(r,base),:]=np.where(valid,vals,0)
    P=len(levels_list)
    W=np.zeros((P,K),dtype=np.int64)
    const=np.zeros(P,dtype=np.int64)
    for pi,levels in enumerate(levels_list):
        Lp=sum(u-1 for u in levels)
        const[pi]=n*(n-1)*(q-1)-n*Lp
        for r in range(2,q+1):
            for ct in count_vectors(b,r):
                base=sum(ct[i]*(levels[i]-1) for i in range(b))+1
                if base<=q:
                    W[pi,idx(r,base)]+=1
    best=None; bestinfo=None
    chunk=200
    for start in range(0,P,chunk):
        Wc=W[start:start+chunk]
        Fc=Wc@G + const[start:start+chunk,None]
        mn=Fc.min()
        if best is None or mn<best:
            ai,si=np.unravel_index(Fc.argmin(),Fc.shape)
            best=int(mn); bestinfo=(levels_list[start+ai],samples[si])
    return best,bestinfo,len(samples),P

if __name__=='__main__':
    import sys
    q=int(sys.argv[1]); b=int(sys.argv[2])
    best,info,ns,npatt=batching(q,b)
    print(f'q={q} b={b} n={b+1} best={best} info={info} samples={ns} patterns={npatt}')

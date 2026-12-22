#!/usr/bin/env python3
"""DP over concentrated Boolean band paths: active rows 2..R (initial segment),
a_2<=...<=a_R, 1<=a_r<=min(r,q+1-r). strong_gap=K_q(n)+sum weights."""
from math import comb

def B(n,r): return comb(n+r-2,r)
def K(q,n): return n*(n-1)*(q-1)+comb(n+q-2,q-1)-n*n

def analyze(q,n):
    # returns dict: min_gap, min_path, and optionally all (gap,path)?
    best=(K(q,n), ())
    if q<2: return best
    mx2=min(2,q-1)
    dp={}
    for a in range(1,mx2+1):
        j=2+a-1
        w=(n*(q-j)-q)*B(n,2)
        dp[a]=(w,(a,))
    for a,(val,path) in dp.items():
        tot=K(q,n)+val
        if tot<best[0]: best=(tot,path)
    for r in range(3,q+1):
        mx=min(r,q+1-r)
        if mx<1: break
        nd={}
        for aprev,(val,path) in dp.items():
            for a in range(aprev,mx+1):
                j=r+a-1
                w=(n*(q-j)-q)*B(n,r)
                nv=val+w
                if a not in nd or nv<nd[a][0]:
                    nd[a]=(nv,path+(a,))
        dp=nd
        for a,(val,path) in dp.items():
            tot=K(q,n)+val
            if tot<best[0]: best=(tot,path)
    return best

def enumerate_paths_with_gap_range(q,n,lo,hi):
    """All Boolean paths with strong_gap in [lo,hi], via DFS with no pruning."""
    out=[]
    Bs=[0]*(q+1)
    for r in range(2,q+1): Bs[r]=B(n,r)
    K0=K(q,n)
    # row 2 active always for nonempty
    def dfs(r,aprev,val,path):
        # option stop before r (only if r>2 or path nonempty)
        if path:
            tot=K0+val
            if lo<=tot<=hi: out.append((tot,path))
        if r>q: return
        mx=min(r,q+1-r)
        if mx<aprev: return
        for a in range(aprev,mx+1):
            j=r+a-1
            w=(n*(q-j)-q)*Bs[r]
            dfs(r+1,a,val+w,path+(a,))
    # start at r=2
    mx2=min(2,q-1)
    for a in range(1,mx2+1):
        j=2+a-1
        w=(n*(q-j)-q)*Bs[2]
        dfs(3,a,w,(a,))
    # also empty path
    if lo<=K0<=hi: out.append((K0,()))
    # dedupe? no duplicates: each path corresponds to unique stopping
    return out

if __name__=='__main__':
    for n in [3,4,5]:
        print('n',n)
        for q in range(max(10,n),21):
            g,p=analyze(q,n)
            print(f'  q={q} min={g} path={p}')

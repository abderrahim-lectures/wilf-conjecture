from math import comb
from functools import lru_cache

def multiset_compositions(levels, caps, r):
    # yield tuples of multiplicities for levels (indices) summing r, <= caps
    k=len(levels)
    def rec(i,rem,cur):
        if i==k:
            if rem==0: yield tuple(cur)
            return
        for c in range(rem+1):
            cur.append(c)
            yield from rec(i+1,rem-c,cur)
            cur.pop()
    yield from rec(0,r,[])

def sharp_caps(q, b, rho, m):
    # b dict/list index 1..q-1
    levels=[i for i in range(1,q) if b[i]>0]
    caps=[b[i] for i in levels]
    rstar=m-1-rho
    # precompute list of (r,s,c1,Cprod) multiplicities for each r
    byr={r:[] for r in range(2,q+1)}
    for r in range(2,q+1):
        for comp in multiset_compositions(levels,caps,r):
            s=sum(levels[t]*comp[t] for t in range(len(levels)))
            c1=comp[levels.index(1)] if 1 in levels else 0
            C=1
            for t,c in enumerate(comp):
                if c>0:
                    C*=comb(b[levels[t]]+c-1,c)
            byr[r].append((s,c1,C))
    res=[0]*(q+1)
    for j in range(2,q+1):
        tot=0
        for r in range(2,q+1):
            for s,c1,C in byr[r]:
                lo=max((j-s)*m-rho, c1-(r-c1)*rho)
                hi=min((j+1-s)*m-rho, r*rstar+1)
                if hi>lo:
                    tot += min(C, hi-lo)
        res[j]=tot
    return res

def row_q4(line):
    keys=['n','p1','p2','p3','al1','al2','al3','A','P','H','delta','LT','L','m','e','rho','WT','W0T','cap4']
    return dict(zip(keys,map(int,line.split())))

def parse_generic(line,q):
    vals=list(map(int,line.split()))
    L0=vals[0]; al=[0]+vals[1:q]; p2=vals[q:2*q-2]
    rest=vals[2*q-2:]
    n,D,delta,aq,pq,m,e,rho=rest[:8]
    alpha=al+[aq]  # length q+1, alpha[0..q]
    p=[0]*(q+1); p[1]=alpha[1]+1
    for idx,v in enumerate(p2,start=2): p[idx]=v
    p[q]=pq
    return dict(L0=L0,alpha=alpha,p=p,n=n,D=D,delta=delta,aq=aq,pq=pq,m=m,e=e,rho=rho)

def survives_row(q, alpha, p, rho, m, caps_cache):
    # b_1=alpha1, b_i=p_i for 2<=i<=q-1
    b=[0]*(q+1)
    b[1]=alpha[1]
    for i in range(2,q): b[i]=p[i]
    key=(q,tuple(b),rho,m)
    if key in caps_cache:
        cap=caps_cache[key]
    else:
        cap=sharp_caps(q,b,rho,m); caps_cache[key]=cap
    for j in range(2,q):
        if alpha[j]-p[j] > cap[j]: return False
    if alpha[q] > cap[q]: return False
    return True

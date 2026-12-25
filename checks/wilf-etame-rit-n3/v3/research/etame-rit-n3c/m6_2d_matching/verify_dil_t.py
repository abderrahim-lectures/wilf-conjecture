#!/usr/bin/env python3
"""Verify the general t-dilation lower bound:
vm(G(D_t(Y))) >= t^2 vm(G(Y)) + 2t^2 - 2 for 2D downsets Y with |Y|>=2.
Constructs an explicit matching from an exact maximum matching of G(Y)
(computed by networkx) and verifies it directly against G(D_t(Y)).
"""
import networkx as nx
from explore2d import partitions, points_from_part, build_graph

def exact_vm_pairs(lam, t=1):
    """return (vm, pairs, loops) for G(D_t(lam)); for t=1 gives G(Y)."""
    if t == 1:
        pts = points_from_part(lam)
    else:
        rows = []
        for w in lam:
            rows += [t*w]*t
        pts = points_from_part(tuple(rows))
    S = set(pts) | {(0,0,0)}
    G = build_graph(pts)
    M = nx.algorithms.matching.max_weight_matching(G, maxcardinality=False)
    pairs=[]; loops=[]; cov=0
    def isdum(z): return isinstance(z,tuple) and len(z)==2 and isinstance(z[0],str)
    for u,v in M:
        if isdum(u): loops.append((v[0],v[1])); cov+=1
        elif isdum(v): loops.append((u[0],u[1])); cov+=1
        else: pairs.append(((u[0],u[1]),(v[0],v[1]))); cov+=2
    return cov, pairs, loops

def corners(lam):
    return [(i,w-1) for i,w in enumerate(lam) if i+1==len(lam) or lam[i+1]<w]

def dil_rows(lam,t):
    rows=[]
    for w in lam: rows += [t*w]*t
    return tuple(rows)

def verify(lam,t):
    n=sum(lam)
    if n<2: return None
    vmY,yp,yl = exact_vm_pairs(lam,1)
    vmX,xp,xl = exact_vm_pairs(lam,t)
    # build lifted matching
    pairs=[]; loops=[]
    for (u,v) in yp:
        for a in range(t):
            for b in range(t):
                p=(t*u[0]+a, t*u[1]+b)
                q=(t*v[0]+(t-1-a), t*v[1]+(t-1-b))
                pairs.append((p,q))
    for u in yl:
        for a in range(t):
            for b in range(t):
                a2,b2=t-1-a,t-1-b
                p=(t*u[0]+a, t*u[1]+b)
                q=(t*u[0]+a2, t*u[1]+b2)
                if (a,b) <= (a2,b2):
                    if (a,b)==(a2,b2): loops.append(p)
                    else: pairs.append((p,q))
    c=corners(lam)[0]
    assert c!=(0,0)
    for a in range(t):
        for b in range(t):
            if (a,b)==(0,0): continue
            p=(a,b)
            q=(t*c[0]+(t-1-a), t*c[1]+(t-1-b))
            pairs.append((p,q))
    # verify matching in G(D_t(Y))
    rows=dil_rows(lam,t)
    h=len(rows)
    S=set((i,j) for i in range(h) for j in range(rows[i]))
    used=set(); cov=0
    for p,q in pairs:
        assert p in S and q in S and p!=(0,0) and q!=(0,0), (lam,t,'endpoint',p,q)
        assert p!=q and p not in used and q not in used, (lam,t,'overlap',p,q)
        assert (p[0]+q[0],p[1]+q[1]) in S, (lam,t,'sum',p,q)
        used.add(p);used.add(q);cov+=2
    for p in loops:
        assert p in S and p!=(0,0) and p not in used
        assert (2*p[0],2*p[1]) in S
        used.add(p);cov+=1
    bound=t*t*vmY+2*t*t-2
    assert cov==bound, (lam,t,cov,bound)
    assert vmX>=cov, (lam,t,vmX,cov)
    return (n,vmY,vmX,cov,bound)

if __name__=="__main__":
    cnt=0
    for t in [2,3,4]:
        for n in range(2,11):
            for lam in partitions(n):
                r=verify(lam,t)
                if r:
                    cnt+=1
                    nY,vmY,vmX,cov,bound=r
                    assert cov>=bound
        print("t",t,"ok", flush=True)
    print("dilation lifted matching verified for",cnt,"(Y,t) pairs")
    # spot check exact identity vmX == t^2 vmY + 2t^2-2 on small Y
    for t in [2,3]:
        for n in range(2,9):
            for lam in partitions(n):
                nY,vmY,vmX,cov,bound=verify(lam,t)
                if vmX!=bound:
                    print("non-exact:",lam,t,vmX,bound)
    print("spot exactness check done")

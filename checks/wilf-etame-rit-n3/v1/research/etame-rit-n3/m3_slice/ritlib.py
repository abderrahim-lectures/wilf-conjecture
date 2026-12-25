"""Small exact library for RIT n=3 exploration (integer arithmetic only)."""
import itertools, sys, subprocess, os
from itertools import product as iproduct
import networkx as nx

def tuples_downset(X):
    return set(X)

def graph_invariants(X):
    """Exact (m,s,D,V,E,loops,corners,vm) for a downset X in N^3."""
    Xs = set(X)
    m = len(Xs)
    s = sum(1 for i in range(3) if tuple(1 if j==i else 0 for j in range(3)) in Xs)
    D = sum(1 for u in Xs if sum(u) >= 2)
    V=set(); E=set(); loops=set()
    # enumerate decompositions of each w in X of degree >=2
    for w in Xs:
        if sum(w) < 2: continue
        ranges=[range(w[i]+1) for i in range(3)]
        for u in iproduct(*ranges):
            if not any(u): continue
            v=(w[0]-u[0], w[1]-u[1], w[2]-u[2])
            if not any(v): continue
            if u > v: continue
            V.add(u); V.add(v)
            if u == v: loops.add(u)
            else: E.add((u,v))
    Xsorted = sorted(Xs)
    corners = [u for u in Xsorted if not any(u!=v and all(u[i]<=v[i] for i in range(3)) for v in Xsorted)]
    # sanity identity: non-vertices among X* are exactly corners
    assert any(Xs) or m==1
    if m>1:
        assert len(V) == m-1-len(corners), (m, len(V), len(corners))
    vm = vm_exact(V,E,loops)
    return dict(m=m,s=s,D=D,V=V,E=E,loops=loops,corners=corners,vm=vm,
                margin=(s+1)*vm - 2*D)

def greedy_vm(V,E,loops):
    base=len(loops)
    el=[]
    for u,v in E:
        wt=(0 if u in loops else 1)+(0 if v in loops else 1)
        if wt>0: el.append((wt,u,v))
    el.sort(reverse=True)
    used=set(); tot=0
    for wt,u,v in el:
        if u in used or v in used: continue
        used.add(u); used.add(v); tot+=wt
    return base+tot

def vm_exact(V,E,loops):
    V=list(V); idx={u:i for i,u in enumerate(V)}; n=len(V)
    G=nx.Graph(); G.add_nodes_from(range(n))
    base=len(loops)
    for u,v in E:
        wt=(0 if u in loops else 1)+(0 if v in loops else 1)
        if wt>0: G.add_edge(idx[u],idx[v],weight=wt)
    mw=0
    if G.number_of_edges():
        M=nx.max_weight_matching(G,maxcardinality=False)
        mw=sum(G[a][b]['weight'] for a,b in M)
    return base+mw

def has_injection_py(X, m):
    """Exhaustive linear injection phi(i)=a.i mod m on X (n=3); bitmask over c."""
    Xl=list(X)
    full=(1<<m)-1
    masks=[[0]*m for _ in range(m)]
    for d in range(m):
        for R in range(m):
            mk=0
            for c in range(m):
                if (R+d*c)%m==0: mk|=1<<c
            masks[d][R]=mk
    diffs=[(Xl[u][0]-Xl[v][0],Xl[u][1]-Xl[v][1],Xl[u][2]-Xl[v][2])
           for u in range(len(Xl)) for v in range(u+1,len(Xl))]
    for a in range(m):
        for b in range(m):
            bad=0; ok=True
            for dx,dy,dz in diffs:
                R=(dx*a+dy*b)%m
                dz%=m
                if dz==0:
                    if R==0: ok=False; break
                else:
                    bad|=masks[dz][R]
                    if bad==full: ok=False; break
            if ok:
                for c in range(m):
                    if not (bad>>c)&1: return (a,b,c)
    return None

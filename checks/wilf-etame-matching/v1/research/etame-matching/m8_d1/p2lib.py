#!/usr/bin/env python3
from functools import lru_cache
import itertools, networkx as nx

def partitions(n,maxpart=None):
    if n==0:
        yield []
        return
    if maxpart is None or maxpart>n: maxpart=n
    for first in range(maxpart,0,-1):
        for rest in partitions(n-first,first):
            yield [first]+rest

def shape_from_part(part):
    # columns i=0..len-1 height part[i], points (i,j) 0<=j<part[i]
    return set((i,j) for i,h in enumerate(part) for j in range(h))

def vm_shape(X):
    # variables (1,0),(0,1) both in X
    Xset=set(X)
    Xstar=[u for u in Xset if u!=(0,0)]
    edges=[]; V=set(); loops=set()
    # edges pairs u<=v nonzero with u+v in X
    for a in range(len(Xstar)):
      u=Xstar[a]
      for b in range(a,len(Xstar)):
        v=Xstar[b]
        w=(u[0]+v[0],u[1]+v[1])
        if w in Xset:
          V.add(u); V.add(v)
          if u==v: loops.add(u); edges.append((u,u))
          else: edges.append((u,v))
    lam=len(loops)
    L=sorted(V); idx={v:i for i,v in enumerate(L)}
    G=nx.Graph(); G.add_nodes_from(range(len(L)))
    for u,v in edges:
      if u==v: continue
      wt=(0 if u in loops else 1)+(0 if v in loops else 1)
      if wt>0: G.add_edge(idx[u],idx[v],weight=wt)
    mw=0
    if G.number_of_edges():
      M=nx.max_weight_matching(G,maxcardinality=False)
      mw=sum(G[a][b]['weight'] for a,b in M)
    return lam+mw,len(V),len(loops)

def residue_inj(part,m):
    X=shape_from_part(part)
    for a in range(m):
      for b in range(m):
        seen=set(); ok=True
        for (i,j) in X:
          r=(i*a+j*b)%m
          if r in seen: ok=False;break
          seen.add(r)
        if ok: return (a,b)
    return None


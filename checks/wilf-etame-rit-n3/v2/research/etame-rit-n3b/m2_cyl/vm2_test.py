import sys,os
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../research/etame-rit-n3'))
import networkx as nx
from functools import lru_cache
@lru_cache(None)
def parts(n,mx):
    if n==0: return ((),)
    if mx>n: mx=n
    return tuple((f,)+r for f in range(mx,0,-1) for r in parts(n-f,f))
def pts(p): return [(i,j) for i,h in enumerate(p) for j in range(h)]
def vm2(Y):
    S=set(Y); V=list(Y); idx={u:i for i,u in enumerate(V)}; n=len(V)
    # max weight matching with loops: brute networkx: loops cover 1; model dummy? compute exact subset dp small n<=20 maybe
    L=[u for u in V if (2*u[0],2*u[1]) in S]
    E=[(u,v) for a,u in enumerate(V) for v in V[a+1:] if (u[0]+v[0],u[1]+v[1]) in S]
    G=nx.Graph(); G.add_nodes_from(range(n))
    for u,v in E:
        wt=(0 if u in L else 1)+(0 if v in L else 1)
        if wt: G.add_edge(idx[u],idx[v],weight=wt)
    mw=0
    if G.number_of_edges():
        M=nx.max_weight_matching(G,maxcardinality=False); mw=sum(G[a][b]['weight'] for a,b in M)
    return len(L)+mw
for n in range(1,13):
    wm=10**9; wex=None
    for p in parts(n,n):
        Y=pts(p); v=vm2(Y)
        if v<wm: wm=v; wex=(p,v)
    print(n,wm,wex,'ratio',wm/n)

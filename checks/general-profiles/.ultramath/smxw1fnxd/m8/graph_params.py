import networkx as nx
from semigroup_tools import *

def graph_params(r):
    X=[w for w in r['X'] if w>0]
    Xs=set(X)
    V=set()
    edges=[]
    for i,x in enumerate(X):
        for y in X:
            if x+y in Xs:
                e=(min(x,y),max(x,y))
                if e not in edges:
                    edges.append(e)
                V.add(x); V.add(y)
    # easy: for each x, y in X with x+y in Xs
    G=nx.Graph()
    G.add_nodes_from(V)
    loops=[]; true_edges=[]
    for x,y in edges:
        if x==y: loops.append(x)
        else: G.add_edge(x,y); true_edges.append((x,y))
    lam=len(loops)
    # max weight matching on graph with true edges, weight 2 if both nonloopy, 1 if one loopy, 0 if both loopy
    H=nx.Graph()
    H.add_nodes_from(V)
    L=set(loops)
    for x,y in true_edges:
        w=2-(x in L)-(y in L)
        if w>0: H.add_edge(x,y,weight=w)
    M=nx.max_weight_matching(H, maxcardinality=False, weight='weight')
    wsum=sum(H[u][v]['weight'] for u,v in M)
    k=lam+wsum
    # sanity brute for small
    D=r['dq']-r['n']
    # tau
    tau=sum(r['q']-(w+r['rho'])//r['m'] for w in X)  # level floor((w+rho)/m), delta=q-level
    Pset=set(r['P'])
    VP=sum(1 for v in V if v in Pset)
    VD=len(V)-VP
    return dict(N=len(V),lam=lam,k=k,edges=len(edges),true=len(true_edges),D=D,tau=tau,VP=VP,VD=VD,n=r['n'],q=r['q'])

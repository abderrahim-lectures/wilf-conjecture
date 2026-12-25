#!/usr/bin/env python3
"""Exact checks for even cylinders X = Y x [0, 2h] (|X_1|=3 requires Y has e1,e2).
Compares exact vm(G(X)) with the layer bound 2h*beta(Y)-2+gamma(Y) and the
improved bound (2h+1)(floor(n/2)+1)-2, and checks positive RIT margin.
Exact integer arithmetic via networkx max_weight_matching on integer weights.
"""
import networkx as nx
from explore2d import partitions

def exact_vm_3d(pts):
    S = set(pts)
    pts = sorted(p for p in pts if p != (0,0,0))
    G = nx.Graph()
    G.add_nodes_from(pts)
    for a, u in enumerate(pts):
        if (2*u[0], 2*u[1], 2*u[2]) in S:
            G.add_edge(u, ('d', u), weight=1)
        for b in range(a+1, len(pts)):
            v = pts[b]
            if (u[0]+v[0], u[1]+v[1], u[2]+v[2]) in S:
                G.add_edge(u, v, weight=2)
    M = nx.algorithms.matching.max_weight_matching(G, maxcardinality=False)
    return sum(G[u][v]['weight'] for (u, v) in M)

def beta_bipartite(lam):
    # B(Y): left/right copies of Y, edge y_L z_R iff y+z in Y
    pts = [(i,j) for i,w in enumerate(lam) for j in range(w)]
    S = set(pts)
    G = nx.Graph()
    L = [('L', y) for y in pts]
    R = [('R', y) for y in pts]
    G.add_nodes_from(L); G.add_nodes_from(R)
    for y in pts:
        for z in pts:
            if (y[0]+z[0], y[1]+z[1]) in S:
                G.add_edge(('L', y), ('R', z))
    return nx.algorithms.bipartite.maximum_matching(G, top_nodes=L).__len__() // 2

def gamma_exact(lam):
    pts = [(i,j) for i,w in enumerate(lam) for j in range(w)]
    S=set(pts); G=nx.Graph(); G.add_nodes_from(pts)
    for a,u in enumerate(pts):
        if (2*u[0],2*u[1]) in S:
            G.add_edge(u,('d',u),weight=1)
        for b in range(a+1,len(pts)):
            v=pts[b]
            if (u[0]+v[0],u[1]+v[1]) in S:
                G.add_edge(u,v,weight=2)
    M=nx.algorithms.matching.max_weight_matching(G,maxcardinality=False)
    return sum(G[u][v]['weight'] for (u,v) in M)

if __name__=="__main__":
    rows=[]
    checked=0
    for n in range(3,6):
        for lam in partitions(n):
            if len(lam)<2 or lam[0]<2: continue  # need |Y_1|=2 so |X_1|=3
            Y=[(i,j) for i,w in enumerate(lam) for j in range(w)]
            b=beta_bipartite(lam); g=gamma_exact(lam); nY=sum(lam)
            for h in [1,2]:
                if (2*h+1)*nY > 24: continue
                pts=[(i,j,k) for (i,j) in Y for k in range(2*h+1)]
                vm=exact_vm_3d(pts)
                m=len(pts)
                bound=2*h*b-2+g
                impr=(2*h+1)*(nY//2+1)-2
                margin=4*vm-2*(m-4)
                assert vm>=bound, (lam,h,vm,bound)
                assert vm>=impr, (lam,h,vm,impr)
                assert margin>0, (lam,h,vm,m,margin)
                rows.append((lam,nY,h,m,b,g,vm,bound,impr,margin))
                checked+=1
    for r in rows:
        print(r)
    print("checked",checked,"even cylinders; all bounds and positive margins verified")

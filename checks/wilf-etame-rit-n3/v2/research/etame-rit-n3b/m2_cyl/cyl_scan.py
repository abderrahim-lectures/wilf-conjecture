import sys, os, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../research/etame-rit-n3'))
import ritlib as R
import networkx as nx
from functools import lru_cache

@lru_cache(None)
def parts(n,mx):
    if n==0: return ((),)
    if mx>n: mx=n
    out=[]
    for f in range(mx,0,-1):
        for r in parts(n-f,f): out.append((f,)+r)
    return tuple(out)

def pts(p):
    return {(i,j) for i,h in enumerate(p) for j in range(h)}

def vm_net(X):
    V,L,E=R.graph_data(X)
    G=nx.Graph(); G.add_nodes_from(V)
    for u,v in E:
        wt=(0 if u in L else 1)+(0 if v in L else 1)
        if wt: G.add_edge(u,v,weight=wt)
    mw=0
    if G.number_of_edges():
        M=nx.max_weight_matching(G,maxcardinality=False)
        mw=sum(G[a][b]['weight'] for a,b in M)
    return len(L)+mw

def cyl(Y,c):
    return frozenset((i,j,k) for (i,j) in Y for k in range(c+1))

for c in [1,2]:
    stats={}
    worst=(0,None)
    for n in range(9,17):
        cnt=0; ncorn=0; wm=10**9; wex=None
        for p in parts(n,n):
            Y=pts(p)
            X=cyl(Y,c)
            if R.n1_of(X)!=3: continue
            vm=vm_net(X); marg=4*vm-2*(2*n*(c+1)-4) if False else 4*vm-2*(len(X)-4)
            # wait m=n*(c+1)
            m=len(X); marg=4*vm-2*(m-4)
            cor=len(R.corners_of(X))
            ncorn=max(ncorn,cor)
            if marg<wm: wm=marg; wex=(p,m,vm,marg,cor)
            cnt+=1
        stats[n]=(cnt,ncorn,wm,wex)
        if wm<worst[0] or worst[1] is None: worst=(wm,wex)
    print('c=',c,'worst',worst)
    for n in sorted(stats): print('  n',n,'stats',stats[n])

import sys,os
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../../research/etame-rit-n3'))
import ritlib as R, networkx as nx
def pts(p): return {(i,j) for i,h in enumerate(p) for j in range(h)}
def vm_net(X):
    V,L,E=R.graph_data(X); G=nx.Graph(); G.add_nodes_from(V)
    for u,v in E:
        wt=(0 if u in L else 1)+(0 if v in L else 1)
        if wt: G.add_edge(u,v,weight=wt)
    mw=0
    if G.number_of_edges():
        M=nx.max_weight_matching(G,maxcardinality=False); mw=sum(G[a][b]['weight'] for a,b in M)
    return len(L)+mw
def cyl(Y,c): return frozenset((i,j,k) for (i,j) in Y for k in range(c+1))
for p in [(6,3),(4,3,2,1),(5,3,2,1),(5,4,3,2,1),(8,5,2,1),(3,3,3),(7,5,3,1)]:
    Y=pts(p); n=len(Y); cor=len([u for u in Y if (u[0]+1,u[1]) not in Y and (u[0],u[1]+1) not in Y])
    row=[]
    for c in range(1,7):
        X=cyl(Y,c); m=len(X); vm=vm_net(X); V,loops,E=R.graph_data(X)
        row.append((c,m,V and len(V),vm,len(loops)))
    print(p,'n',n,'corn2d',cor,row)

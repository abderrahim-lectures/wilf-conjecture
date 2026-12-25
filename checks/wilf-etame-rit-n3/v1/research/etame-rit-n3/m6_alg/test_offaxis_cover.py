import sys,networkx as nx
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
from lib import all_divsets, graph_from_divset
for Dmax in [5,6]:
    total=0; bad=[]
    for X in all_divsets(2,Dmax):
        if sum(1 for u in X if sum(u)==1)!=2: continue
        # choose axis = coordinate 1 (k). Off-axis vertices: vertices with u[0]>0? coords (y,k) with y>0.
        gd=graph_from_divset(X,2)
        V=gd['V']; E=gd['edges']; L=set(gd['loops'])
        off={u for u in V if u[0]>0}
        if not off: continue
        total+=1
        # weighted matching with big weight for covering off-axis; loops separately?
        # Represent loops as items; build graph where looped vertices can be covered by loop automatically, but using nonloop edge also covers. To test coverage of off-axis: assign each off-axis vertex value 1 if covered.
        # Standard max weight matching formula: loops covered unless used? Simpler: brute DP if |V|<=16 else use ILP? Let's formulate networkx: augment graph with dummy? We can compute max number off-axis covered = max over matchings (loops+edges) of count of off-axis vertices covered.
        # Use weight for loop = 1 if off-axis; edge weight = # off-axis endpoints (weights 0..2); but normal matching can choose edges with weight0 to cover? no need.
        # But loops and edges share vertices; networkx max_weight_matching on graph with loops unsupported; emulate loop by edge to unique dummy vertex with weight 1 if off-axis else 0? If vertex looped, add dummy connected with weight val; matching uses it covers v. Dummy can only match v.
        G=nx.Graph(); idx={u:i for i,u in enumerate(V)}
        for u,v in E:
            if u==v: continue
            if u in V and v in V:
                wt=(1 if u[0]>0 else 0)+(1 if v[0]>0 else 0)
                if wt>0: G.add_edge(idx[u],idx[v],weight=wt)
        dummy_count=0
        for u in L:
            if u[0]>0:
                d=len(V)+dummy_count; dummy_count+=1
                G.add_node(d); G.add_edge(idx[u],d,weight=1)
        M=nx.max_weight_matching(G,maxcardinality=False)
        cov=sum(G[a][b]['weight'] for a,b in M)
        if cov<len(off): bad.append((len(off),cov,len(X),sorted(X),sorted(off)))
    print('Dmax',Dmax,'total',total,'bad',len(bad))
    if bad: print(' first',bad[0][:3],bad[0][4])

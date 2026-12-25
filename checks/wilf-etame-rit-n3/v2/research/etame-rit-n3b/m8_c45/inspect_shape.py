import sys
sys.path.insert(0,'../../../research/etame-rit-n3')
import ritlib as R
import networkx as nx

def inspect(seq):
    X=R.shape_from_seq(seq)
    print('m',len(X),'c',len(R.corners_of(X)))
    print('corners',sorted(R.corners_of(X)))
    V,loops,edges=R.graph_data(X)
    print('V',len(V),'loops',len(loops),sorted(loops))
    print('U',sorted(V-loops))
    print('edges count',len(edges))
    for e in sorted(edges): print(' edge',e)
    print('vm subset dp',R.vm_subset_dp(X))
    # H edges = nonloop edges of box complement matchings
    H=set()
    for w in R.corners_of(X):
        for u in V:
            if all(u[i]<=w[i] for i in range(3)) and u!=w:
                v=tuple(w[i]-u[i] for i in range(3))
                if u!=v:
                    H.add(tuple(sorted((u,v))))
    print('H edges')
    for e in sorted(H): print('  ',e)
    # print slices
    print('seq',seq)
    # matching chosen by nx
    allv=sorted(V); pos={u:i for i,u in enumerate(allv)}
    G=nx.Graph(); G.add_nodes_from(range(len(allv)))
    for u,v in edges:
        wt=(0 if u in loops else 1)+(0 if v in loops else 1)
        if wt>0: G.add_edge(pos[u],pos[v],weight=wt)
    M=nx.max_weight_matching(G,maxcardinality=False)
    print('nx matching',[(allv[u],allv[v],G[u][v]['weight']) for u,v in M])
    print('vm nx', len(loops)+sum(G[u][v]['weight'] for u,v in M))

if __name__=='__main__':
    seq=eval(sys.argv[1])
    inspect(seq)

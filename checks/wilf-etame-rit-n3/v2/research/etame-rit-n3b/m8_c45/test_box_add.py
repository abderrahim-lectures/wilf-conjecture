import sys,time
sys.path.insert(0,'../../../research/etame-rit-n3')
import ritlib as R
import networkx as nx
from collections import Counter

def exact_vm_fast(X):
    V, loops, edges = R.graph_data(X)
    G=nx.Graph(); G.add_nodes_from(V)
    for u,v in edges:
        wt=(0 if u in loops else 1)+(0 if v in loops else 1)
        if wt>0: G.add_edge(u,v,weight=wt)
    mw=0
    if G.number_of_edges():
        M=nx.max_weight_matching(G,maxcardinality=False)
        mw=sum(G[u][v]['weight'] for u,v in M)
    return len(loops)+mw

def union_corners(cs):
    X=set()
    for a,b,c in cs:
        for i in range(a+1):
            for j in range(b+1):
                for k in range(c+1): X.add((i,j,k))
    return frozenset(X)

def main(maxm):
    t0=time.time(); deltas=Counter(); minrec={}
    cache={}
    for seq in R.gen_3d_downsets_max_size(maxm):
        X=R.shape_from_seq(seq); m=len(X)
        cs=sorted(R.corners_of(X)); c=len(cs)
        if c<2 or c>5: continue
        if R.n1_of(X)!=3: continue
        if len(R.graph_data(X)[0])>12: continue
        vmX=exact_vm_fast(X); VX=len(R.graph_data(X)[0]); phiX=2*vmX-VX
        for idx in range(c):
            sub=tuple(cs[j] for j in range(c) if j!=idx)
            Xp=union_corners(sub)
            Vp,Lp,Ep=R.graph_data(Xp)
            vmP=exact_vm_fast(Xp); Vp=len(Vp); phiP=2*vmP-Vp
            d=phiX-phiP
            deltas[d]+=1
            if d not in minrec: minrec[d]=(c,m,cs,idx,phiP,phiX)
    print('time',time.time()-t0,'delta hist',sorted(deltas.items()))
    for d in sorted(minrec)[:5]: print('delta',d,minrec[d])
if __name__=='__main__': main(int(sys.argv[1]))

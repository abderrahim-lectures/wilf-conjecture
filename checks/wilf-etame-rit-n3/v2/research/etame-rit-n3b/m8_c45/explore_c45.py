#!/usr/bin/env python3
import sys, time, itertools
sys.path.insert(0, '../../../research/etame-rit-n3')
import ritlib as R
import networkx as nx
from collections import Counter, defaultdict

def exact_vm(X):
    return R.vm_subset_dp(X) if len(R.graph_data(X)[0]) <= 16 else None

def greedy_vm(X):
    V, loops, edges = R.graph_data(X)
    # order edges by weight; greedy disjoint
    used=set(); extra=0
    e2=[]; e1=[]
    for u,v in edges:
        wt=(0 if u in loops else 1)+(0 if v in loops else 1)
        if wt==2: e2.append((u,v))
        elif wt==1: e1.append((u,v))
    for u,v in e2:
        if u not in used and v not in used:
            used.add(u); used.add(v); extra+=2
    for u,v in e1:
        if u not in used and v not in used:
            used.add(u); used.add(v); extra+=1
    return len(loops)+extra

def netx_vm(X):
    V, loops, edges = R.graph_data(X)
    allv=sorted(V); pos={u:i for i,u in enumerate(allv)}
    G=nx.Graph(); G.add_nodes_from(range(len(allv)))
    for u,v in edges:
        wt=(0 if u in loops else 1)+(0 if v in loops else 1)
        if wt>0: G.add_edge(pos[u],pos[v],weight=wt)
    mw=0
    if G.number_of_edges():
        M=nx.max_weight_matching(G,maxcardinality=False)
        mw=sum(G[u][v]['weight'] for u,v in M)
    return len(loops)+mw

def main(maxm):
    t0=time.time()
    stats=Counter(); best=defaultdict(lambda: 10**9)
    worst={}
    amb=0
    for seq in R.gen_3d_downsets_max_size(maxm):
        X=R.shape_from_seq(seq); m=len(X)
        if R.n1_of(X)!=3: continue
        c=len(R.corners_of(X))
        if c not in (4,5): continue
        stats[c]+=1
        V, loops, edges=R.graph_data(X)
        nV=len(V)
        assert nV==m-1-c
        # threshold need 2vm >= nV + c - 3
        thr=nV+c-3
        g=greedy_vm(X)
        if 2*g>=thr:
            vm_lb=g; exact=False; vm=g
        else:
            amb+=1
            vm=netx_vm(X)
            exact=True
        slack=2*vm-thr
        if slack<best[c]:
            best[c]=slack; worst[c]=(m,seq,slack,vm,len(loops),len(edges),exact)
    print('time',time.time()-t0,'stats',stats,'amb',amb)
    for c in (4,5):
        print('c',c,'best 2vm-(nV+c-3)=',best[c],'worst',worst[c])
if __name__=='__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 20)

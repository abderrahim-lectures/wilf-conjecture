import sys,time,itertools,json
sys.path.insert(0,'../../../research/etame-rit-n3')
import ritlib as R
import networkx as nx
from collections import Counter,defaultdict

def greedy_vm(X):
    V, loops, edges = R.graph_data(X)
    used=set(); extra=0
    for want in (2,1):
        for u,v in edges:
            wt=(0 if u in loops else 1)+(0 if v in loops else 1)
            if wt==want and u not in used and v not in used:
                used.add(u); used.add(v); extra+=wt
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

def canon_corners(cs):
    return min(tuple(sorted(tuple(w[p[i]] for i in range(3)) for w in cs)) for p in itertools.permutations(range(3)))

def main(maxm):
    t0=time.time()
    near=defaultdict(list) # (c,slack) -> list records
    stats=Counter()
    for seq in R.gen_3d_downsets_max_size(maxm):
        X=R.shape_from_seq(seq); m=len(X)
        if R.n1_of(X)!=3: continue
        cs=sorted(R.corners_of(X)); c=len(cs)
        if c not in (4,5): continue
        stats[c]+=1
        V,L,E=R.graph_data(X); nV=len(V)
        thr=nV+c-3
        g=greedy_vm(X)
        sl=2*g-thr
        if sl<=1:
            vm=netx_vm(X)
            # verify exact if nV small
            if nV<=14:
                assert vm==R.vm_subset_dp(X), (m,seq,vm,R.vm_subset_dp(X))
            sl=2*vm-thr
            if sl<=2:
                near[(c,sl)].append((m,tuple(seq),cs,len(L),vm,nV))
    print('time',time.time()-t0,'stats',stats)
    for k in sorted(near):
        recs=near[k]
        canons={}
        for m,seq,cs,nL,vm,nV in recs:
            cc=canon_corners(cs)
            if cc not in canons: canons[cc]=(m,seq,nL,vm,nV)
        print('c,sl',k,'count',len(recs),'canon',len(canons))
        for cc,(m,seq,nL,vm,nV) in sorted(canons.items(), key=lambda kv:(kv[1][0],kv[0]))[:10]:
            print('   m',m,'corners',cc,'L',nL,'vm',vm,'V',nV)
    # save all near records to json
    out=[]
    for k,recs in near.items():
        for m,seq,cs,nL,vm,nV in recs:
            out.append({'c':k[0],'slack':k[1],'m':m,'seq':seq,'corners':cs,'loops':nL,'vm':vm,'V':nV})
    with open('near_c45.json','w') as f: json.dump(out,f,sort_keys=True)
    print('saved',len(out),'records')
if __name__=='__main__': main(int(sys.argv[1]))

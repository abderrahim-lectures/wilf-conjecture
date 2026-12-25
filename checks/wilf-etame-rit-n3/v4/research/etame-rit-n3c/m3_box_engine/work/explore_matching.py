import sys, itertools, time
from ritlib import *
from lb2_formula import eval_LB2

def box_set(w):
    return {(i,j,k) for i in range(w[0]+1) for j in range(w[1]+1) for k in range(w[2]+1)}

def lb1_max(X):
    cs = corners_of(X)
    V, loops, edges = graph_data(X)
    L = loops
    best = -10**9; bestw=None
    for w in cs:
        B = box_set(w)
        val = len(B)-2 + len(L - B)
        if val > best: best=val; bestw=w
    return best, bestw

def box_edges(X):
    cs = corners_of(X)
    Xset = set(X)
    E = set()
    for w in cs:
        for u in box_set(w):
            if u==(0,0,0) or u==w: continue
            v = (w[0]-u[0], w[1]-u[1], w[2]-u[2])
            if u!=v:
                E.add((u,v) if u<v else (v,u))
    return E

def vm_box_only(X):
    V, loops, edges = graph_data(X)
    E = box_edges(X)
    import networkx as nx
    G = nx.Graph(); G.add_nodes_from(V)
    for u,v in E:
        wt = (0 if u in loops else 1)+(0 if v in loops else 1)
        if wt: G.add_edge(u,v,weight=wt)
    M = nx.max_weight_matching(G, maxcardinality=False) if G.number_of_edges() else set()
    used=set(); wsum=0
    for u,v in M:
        used.add(u); used.add(v); wsum += (0 if u in loops else 1)+(0 if v in loops else 1)
    return len(loops)+wsum

def seq_reflection_best(X):
    """For each permutation of corners, greedily add reflection edges available on uncovered vertices.
    Weight = U endpoints covered. Loop vertices always covered separately."""
    cs = corners_of(X)
    V, loops, edges = graph_data(X)
    U = V - loops
    best = -1; bestperm=None
    # precompute pairs per corner
    pairs=[]
    for w in cs:
        ps=[]
        for u in box_set(w):
            if u==(0,0,0) or u==w: continue
            v=(w[0]-u[0],w[1]-u[1],w[2]-u[2])
            if u<v: ps.append((u,v))
        pairs.append(ps)
    c=len(cs)
    for perm in itertools.permutations(range(c)):
        used=set(); score=0
        for idx in perm:
            for (u,v) in pairs[idx]:
                if u in used or v in used: continue
                gain = (1 if u in U else 0)+(1 if v in U else 0)
                if gain>0:
                    used.add(u); used.add(v); score+=gain
                # if gain 0, skip (no benefit)
        if score>best: best=score; bestperm=perm
    return len(loops)+best, bestperm

def analyze(maxm):
    t0=time.time()
    stats = {}  # key (c, deficit etc)
    counts={'c4':0,'c5':0}
    micro=[]
    for seq in gen_3d_downsets_max_size(maxm):
        X=shape_from_seq(seq)
        if n1_of(X)!=3: continue
        cs=corners_of(X); c=len(cs)
        if c not in (4,5): continue
        counts['c%d'%c]+=1
        m=len(X)
        vm=vm_subset_dp(X)
        V,loops,edges=graph_data(X)
        L=loops; U=V-L
        lb1,w1=lb1_max(X)
        mm,best,pair=eval_LB2(cs)
        assert mm==m
        # note eval_LB2 formula uses box union volume, assumes corners generate X (yes)
        vmbox=vm_box_only(X)
        vseq,perm=seq_reflection_best(X)
        need=(m-4+1)//2  # ceil((m-4)/2)
        rec=(m,c,cs,vm,len(V),len(L),len(U),lb1,best,vmbox,vseq,need)
        micro.append(rec)
    print('counts',counts,'time',time.time()-t0,'shapes',len(micro))
    return micro

if __name__=='__main__':
    maxm=int(sys.argv[1]) if len(sys.argv)>1 else 13
    micro=analyze(maxm)
    # report discrepancies
    d_lb2=[]; d_seq=[]; d_box=[]; d_vm=0
    worst=[]
    for rec in micro:
        m,c,cs,vm,Vsz,L,U,lb1,best,vmbox,vseq,need=rec
        worst.append((2*best-(m-4), 2*vm-(m-4), rec))
    worst.sort(key=lambda t:t[0])
    print('min 2*maxLB2-(m-4):', worst[0][0])
    for t in worst[:15]:
        d,ds,rec=t
        m,c,cs,vm,Vsz,L,U,lb1,best,vmbox,vseq,need=rec
        print(f"LB2def={d} vm={vm} need={need} c={c} m={m} V={Vsz} L={L} LB1={lb1} LB2={best} vmbox={vmbox} vseq={vseq} cs={cs}")
    # how often vm == vmbox? vm==maxLB2?
    eq_box=sum(1 for r in micro if r[3]==r[9])
    eq_lb2=sum(1 for r in micro if r[3]==r[8])
    print('vm==vmbox',eq_box,'of',len(micro),'vm==maxLB2',eq_lb2)
    # cases where vseq < need but vm>=need, etc
    bad_seq=[r for r in micro if r[10]<r[11]]
    print('vseq<need count',len(bad_seq))
    for r in bad_seq[:10]:
        m,c,cs,vm,Vsz,L,U,lb1,best,vmbox,vseq,need=r
        print('BADSEQ',m,c,'vm',vm,'need',need,'vseq',vseq,'LB2',best,'vmbox',vmbox,cs)

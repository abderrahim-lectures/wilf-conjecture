import sys, itertools
from ritlib import partitions

def shape2d(part):
    Y=set()
    for i,h in enumerate(part):
        for j in range(h):
            Y.add((i,j))
    return Y

def box2d(w):
    return {(i,j) for i in range(w[0]+1) for j in range(w[1]+1)}

def corners2d(Y):
    out=[]
    for u in Y:
        if (u[0]+1,u[1]) not in Y and (u[0],u[1]+1) not in Y:
            out.append(u)
    return out

def graph2d(Y):
    V=set(Y)
    loops=set(); edges=set()
    Yl=sorted(Y)
    for a,u in enumerate(Yl):
        for v in Yl[a:]:
            s=(u[0]+v[0],u[1]+v[1])
            if s in Y:
                if u==v: loops.add(u)
                else: edges.add((u,v) if u<v else (v,u))
    return V,loops,edges

def gamma_dp(Y):
    V,loops,edges=graph2d(Y)
    allv=sorted(V); n=len(allv)
    adj=[[] for _ in range(n)]
    for u,v in edges:
        wt=(0 if u in loops else 1)+(0 if v in loops else 1)
        if wt:
            i,j=allv.index(u),allv.index(v)
            adj[i].append((j,wt)); adj[j].append((i,wt))
    memo={}
    def dp(mask):
        if mask==0: return 0
        if mask in memo: return memo[mask]
        i=(mask & -mask).bit_length()-1
        best=dp(mask & ~(1<<i))
        for j,wt in adj[i]:
            if (mask>>j)&1:
                val=wt+dp(mask & ~(1<<i) & ~(1<<j))
                if val>best: best=val
        memo[mask]=best
        return best
    return len(loops)+dp((1<<n)-1)

def gamma_box_single(Y):
    # best single-corner box coverage: |B_w| (perfect matching with loops)
    return max(len(box2d(w)) for w in corners2d(Y))

def box_edges2d(Y):
    E=set()
    for w in corners2d(Y):
        for u in box2d(w):
            v=(w[0]-u[0],w[1]-u[1])
            if u!=v:
                E.add((u,v) if u<v else (v,u))
    return E

def gamma_box_only(Y):
    import networkx as nx
    V,loops,edges=graph2d(Y)
    E=box_edges2d(Y)
    G=nx.Graph(); G.add_nodes_from(V)
    for u,v in E:
        wt=(0 if u in loops else 1)+(0 if v in loops else 1)
        if wt: G.add_edge(u,v,weight=wt)
    M=nx.max_weight_matching(G,maxcardinality=False) if G.number_of_edges() else set()
    wsum=sum((0 if u in loops else 1)+(0 if v in loops else 1) for u,v in M)
    return len(loops)+wsum

def seq_boxes2d(Y):
    cs=corners2d(Y)
    V,loops,edges=graph2d(Y)
    U=V-loops
    pairs=[]
    for w in cs:
        ps=[]
        for u in box2d(w):
            v=(w[0]-u[0],w[1]-u[1])
            if u<v: ps.append((u,v))
        pairs.append(ps)
    best=-1
    for perm in itertools.permutations(range(len(cs))):
        used=set(); sc=0
        for idx in perm:
            for u,v in pairs[idx]:
                if u in used or v in used: continue
                gain=(1 if u in U else 0)+(1 if v in U else 0)
                if gain>0:
                    used.add(u); used.add(v); sc+=gain
        if sc>best: best=sc
    return len(loops)+best

if __name__=='__main__':
    N=int(sys.argv[1]) if len(sys.argv)>1 else 18
    tot=0; minD=10**9; minDbox=10**9; badbox=0; badseq=0; eq_tot=0
    for n in range(1,N+1):
        for part in partitions(n):
            Y=shape2d(part)
            g=gamma_dp(Y)
            gb=gamma_box_only(Y)
            gs=seq_boxes2d(Y)
            if gb!=g: badbox+=1; print('VMBOX DIFF',part,g,gb,gs)
            if gs<g: badseq+=1; 
            if 2*g-n<minD: minD=2*g-n; arg=(part,g,gb,gs)
            if 2*gb-n<minDbox: minDbox=2*gb-n
            tot+=1
    print('total',tot,'min 2gamma-n',minD,'min box',minDbox,'arg',arg)
    print('badbox',badbox,'badseq',badseq)

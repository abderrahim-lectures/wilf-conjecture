import sys,random,time
sys.path.insert(0,'../../../research/etame-rit-n3')
import ritlib as R
import networkx as nx

def downset_from_corners(cs):
    X=set()
    for a,b,c in cs:
        for i in range(a+1):
            for j in range(b+1):
                for k in range(c+1):
                    X.add((i,j,k))
    return frozenset(X)

def greedy_vm(X):
    V, loops, edges = R.graph_data(X)
    used=set(); extra=0
    for want in (2,1):
        for u,v in edges:
            wt=(0 if u in loops else 1)+(0 if v in loops else 1)
            if wt==want and u not in used and v not in used:
                used.add(u); used.add(v); extra+=wt
    return len(loops)+extra

def exact_vm(X):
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

def rand_antichain(c,N,weights=None):
    # generate random antichain by rejection from random points
    pts=set()
    tries=0
    while len(pts)<c and tries<10000:
        tries+=1
        p=(random.randrange(N+1),random.randrange(N+1),random.randrange(N+1))
        if p==(0,0,0): continue
        if any(all(p[i]<=q[i] for i in range(3)) or all(q[i]<=p[i] for i in range(3)) for q in pts):
            continue
        pts.add(p)
    return sorted(pts) if len(pts)==c else None

if __name__=='__main__':
    seed=int(sys.argv[1]) if len(sys.argv)>1 else 0
    random.seed(seed)
    t0=time.time()
    worst=[]
    for it in range(3000):
        c=random.choice([4,5])
        N=random.choice([3,4,5,6,8,10,12,16])
        cs=rand_antichain(c,N)
        if not cs: continue
        # require all e_i covered: each corner union has coords >=1 somewhere each axis
        if not all(any(w[i]>=1 for w in cs) for i in range(3)): continue
        X=downset_from_corners(cs)
        if len(X)>150: continue # limit
        m=len(X); nV=m-1-c
        V,L,E=R.graph_data(X)
        assert nV==len(V)
        g=greedy_vm(X)
        ratio=(2*g)/nV if nV else 99
        if ratio<1.0:
            vm=exact_vm(X)
            slack=4*vm-2*(m-4)
            worst.append((slack,m,c,cs,len(L),vm))
    worst.sort()
    print('time',time.time()-t0,'tested shapes with low greedy; worst 20:')
    for w in worst[:20]: print(w)

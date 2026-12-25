import heapq,itertools,math,sys,collections
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
from lib import all_divsets
sys.path.insert(0,'../../../research/etame-matching')
from verify_divset_residue import has_injection

def standard_weight(a,m,w):
    # minimize w.u in each residue class; tie-break lex ascending (i,j,k)
    n=3
    INF=10**18
    dist=[INF]*m; dist[0]=0
    pq=[(0,0)]  # cost, residue? need lex tuple as secondary too
    # state: cost, tuple, residue; Dijkstra with cost primary, lex tuple secondary; since costs positive and lex additive monotone
    best=[None]*m; best[0]=(0,0,0)
    # Use priority queue (cost, tuple, residue)
    pq=[(0,(0,0,0),0)]
    seen=[False]*m
    while pq:
        c,tup,r=heapq.heappop(pq)
        if seen[r]: continue
        seen[r]=True; best[r]=tup
        for i in range(3):
            nr=(r+a[i])%m
            if not seen[nr]:
                nt=list(tup); nt[i]+=1; nt=tuple(nt)
                heapq.heappush(pq,(c+w[i],nt,nr))
    if any(not s for s in seen): return None
    return frozenset(best)

def all_shapes_weights(m,wmax=8):
    shapes=set()
    for a in itertools.product(range(m),repeat=3):
        if math.gcd(math.gcd(a[0],a[1]),math.gcd(a[2],m))!=1: continue
        for w in itertools.product(range(1,wmax+1),repeat=3):
            X=standard_weight(a,m,w)
            if X is not None: shapes.add(X)
    return shapes

if __name__=='__main__':
    inj=collections.defaultdict(set)
    for X in all_divsets(3,3):
        if sum(1 for u in X if sum(u)==1)==3 and has_injection(X,3,len(X)):
            inj[len(X)].add(X)
    for m in range(4,13):
        sh=all_shapes_weights(m,6)
        cov=len(inj.get(m,set())&sh); tot=len(inj.get(m,set()))
        print('m',m,'weights shapes',len(sh),'inj_deg3',tot,'covered',cov,'missing',tot-cov)

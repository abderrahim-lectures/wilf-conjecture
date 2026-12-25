import sys, itertools, collections, heapq, math, time
sys.path.insert(0,'../../../research/cross-domain-connections/m1-divsets-graph')
from lib import graph_from_divset
sys.path.insert(0,'../../../research/etame-matching')
from verify_divset_residue import vm_dp

def standard_downset(a, m, n=3):
    """Degree-lex minimal monomial in each residue mod m; return frozenset or None if not surjective.
    Degree-lex with x1>x2>x3 compare exponent tuples ascending (smaller i preferred)."""
    # BFS for min degree
    INF=10**9
    dist=[INF]*m; dist[0]=0
    dq=collections.deque([0])
    steps=[(a[i]%m, i) for i in range(n)]
    while dq:
        r=dq.popleft()
        for s,i in steps:
            nr=(r+s)%m
            if dist[nr]==INF:
                dist[nr]=dist[r]+1; dq.append(nr)
    if any(d==INF for d in dist): return None
    maxd=max(dist)
    # layer DP: best tuple at each residue with exact degree d
    # store dict r->tuple for current layer; we need minimal tuple per residue at its min degree only
    best_layer={0:(0,0,0)}
    result={0:(0,0,0)}
    found=1
    for d in range(1,maxd+1):
        nxt={}
        for r,tup in best_layer.items():
            for s,i in steps:
                nr=(r+s)%m
                nt=list(tup); nt[i]+=1; nt=tuple(nt)
                # only need states with dist[nr]==d? Since min degree of nr might be < d; but to reach other nodes at min degree d we need paths that may not be min degree to intermediate? If dist[nr]<d, path not useful as prefix of a min-degree path to target (a prefix of min-degree path must have min degree for its residue, else replace with shorter gives shorter target). So restrict dist[nr]==d.
                if dist[nr]==d:
                    old=nxt.get(nr)
                    if old is None or nt<old: nxt[nr]=nt
        for r,tup in nxt.items():
            if r not in result:
                # lex-min among degree d is nxt[r], since all same degree and we took min
                result[r]=tup
                found+=1
        best_layer=nxt
        if found==m: break
    if found!=m:
        return None
    return frozenset(result.values())

def stats(X,n=3):
    m=len(X); n1=sum(1 for u in X if sum(u)==1); D=m-1-n1
    if D==0: return m,n1,D,0,0,0
    cs=[u for u in X if all(tuple(u[:i]+(u[i]+1,)+u[i+1:]) not in X for i in range(n))]
    gd=graph_from_divset(X,n)
    # greedy lower bound
    loops=gd['loops']; E=gd['edges']; L=set(loops)
    el=[]
    for u,v in E:
        if u==v: continue
        wt=(0 if u in L else 1)+(0 if v in L else 1)
        if wt>0: el.append((wt,u,v))
    el.sort(reverse=True)
    used=set(); g=0
    for wt,u,v in el:
        if u in used or v in used: continue
        used.add(u); used.add(v); g+=wt
    greedy=len(L)+g
    return m,n1,D,len(cs),greedy,len(gd['V'])

def run(mmax):
    t=time.time(); total=0; uniq=0; wildcand=[]
    seen_shapes=set()
    for m in range(1,mmax+1):
        shapes=set()
        for a in itertools.product(range(m),repeat=3):
            if math.gcd(math.gcd(a[0],a[1]),math.gcd(a[2],m))!=1: continue
            X=standard_downset(a,m)
            if X is not None: shapes.add(X)
        for X in shapes:
            m_,n1,D,c,greedy,nV=stats(X)
            if D>0 and 4*greedy<2*D:
                wildcand.append((m,n1,D,c,greedy,X))
        print('m',m,'shapes',len(shapes),'cum',time.time()-t,flush=True)
    print('total unique',sum(1 for _ in [0]),'wild candidates',len(wildcand))
    for w in wildcand[:20]:
        print('cand',w[:5],'mins',min(w[5]),len(w[5]))

if __name__=='__main__':
    run(int(sys.argv[1]) if len(sys.argv)>1 else 12)
